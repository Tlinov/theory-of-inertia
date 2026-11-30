/* The same resident handovers and FIFO prerequisites as causal_ports.py.
 * No tick, metric or force is used to enable an action. Only returned
 * envelopes do that. Python receives every message and every live body step.
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdlib.h>
#include <limits.h>

typedef struct { int slots[2], head, count; } Channel;
typedef struct {
    int n, e, *offset, *neighbor, *reverse, *resident, *carrier;
    int *ready, head, count, phase, *scratch;
    unsigned char *queued, *active;
    unsigned long long *observed;
    Channel *channels;
    PyObject **payload;
} Network;

static void destroy(PyObject *capsule) {
    Network *w=PyCapsule_GetPointer(capsule,"period.ports");
    if (!w) { PyErr_Clear(); return; }
    if(w->payload) for(int i=0;i<w->e;i++) Py_XDECREF(w->payload[i]);
    free(w->offset);free(w->neighbor);free(w->reverse);free(w->resident);
    free(w->carrier);free(w->ready);free(w->scratch);free(w->queued);
    free(w->active);free(w->observed);free(w->channels);free(w->payload);free(w);
}

static PyObject *create(PyObject *self,PyObject *args) {
    PyObject *rows,*active;
    if(!PyArg_ParseTuple(args,"OO",&rows,&active)) return NULL;
    PyObject *sequence=PySequence_Fast(rows,"neighbors must be a sequence");
    if(!sequence)return NULL;
    Network *w=calloc(1,sizeof(*w));
    if(!w){Py_DECREF(sequence);return PyErr_NoMemory();}
    PyObject *capsule=PyCapsule_New(w,"period.ports",destroy);
    if(!capsule){free(w);Py_DECREF(sequence);return NULL;}
    w->n=(int)PySequence_Fast_GET_SIZE(sequence);
    w->offset=calloc(w->n+1,sizeof(int));
    if(!w->offset)goto nomem;
    for(int i=0;i<w->n;i++){
        Py_ssize_t size=PySequence_Size(PySequence_Fast_GET_ITEM(sequence,i));
        if(size<1){PyErr_SetString(PyExc_ValueError,"A mediator needs a neighboring return");goto fail;}
        w->offset[i+1]=w->offset[i]+(int)size;
    }
    w->e=w->offset[w->n];
#define ALLOC(member,number,type) w->member=calloc(number,sizeof(type));if(!w->member)goto nomem
    ALLOC(neighbor,w->e,int);ALLOC(reverse,w->e,int);ALLOC(resident,w->n,int);
    ALLOC(carrier,w->e,int);ALLOC(ready,w->n,int);ALLOC(scratch,w->e,int);
    ALLOC(queued,w->n,unsigned char);ALLOC(active,w->n,unsigned char);
    ALLOC(observed,w->n,unsigned long long);ALLOC(channels,w->e,Channel);
    ALLOC(payload,w->e,PyObject*);
#undef ALLOC
    for(int i=0;i<w->n;i++){
        PyObject *row=PySequence_Fast(PySequence_Fast_GET_ITEM(sequence,i),"neighbor row");
        if(!row)goto fail;
        for(int k=0;k<w->offset[i+1]-w->offset[i];k++){
            int e=w->offset[i]+k;
            w->neighbor[e]=(int)PyLong_AsLong(PySequence_Fast_GET_ITEM(row,k));
            if(PyErr_Occurred() || w->neighbor[e]<0 || w->neighbor[e]>=w->n){Py_DECREF(row);PyErr_SetString(PyExc_ValueError,"Invalid neighbor");goto fail;}
            w->channels[e].slots[0]=e;w->channels[e].count=1;w->carrier[e]=w->n+e;
        }
        Py_DECREF(row);
        w->resident[i]=i;w->ready[i]=i;w->queued[i]=1;
    }
    for(int a=0;a<w->n;a++) for(int e=w->offset[a];e<w->offset[a+1];e++){
        int b=w->neighbor[e], found=-1;
        for(int r=w->offset[b];r<w->offset[b+1];r++)if(w->neighbor[r]==a){found=r;break;}
        if(found<0){PyErr_SetString(PyExc_ValueError,"A port needs its reciprocal participation");goto fail;}
        w->reverse[e]=found;
    }
    PyObject *enabled=PySequence_Fast(active,"active participants");
    if(!enabled)goto fail;
    for(Py_ssize_t i=0;i<PySequence_Fast_GET_SIZE(enabled);i++){
        long at=PyLong_AsLong(PySequence_Fast_GET_ITEM(enabled,i));
        if(at<0 || at>=w->n || PyErr_Occurred()){Py_DECREF(enabled);PyErr_SetString(PyExc_ValueError,"Invalid active participant");goto fail;}
        w->active[at]=1;
    }
    Py_DECREF(enabled);Py_DECREF(sequence);w->count=w->n;return capsule;
nomem:PyErr_NoMemory();
fail:Py_DECREF(sequence);Py_DECREF(capsule);return NULL;
}

static void wake(Network *w,int at){
    if(w->queued[at])return;
    for(int e=w->offset[at];e<w->offset[at+1];e++)if(!w->channels[w->reverse[e]].count)return;
    w->ready[(w->head+w->count)%w->n]=at;w->count++;w->queued[at]=1;
}

static PyObject *run(PyObject *self,PyObject *args){
    PyObject *capsule,*callback;unsigned long long limit;int cyclic=0;
    if(!PyArg_ParseTuple(args,"OOK|p",&capsule,&callback,&limit,&cyclic))return NULL;
    Network *w=PyCapsule_GetPointer(capsule,"period.ports");if(!w)return NULL;
    unsigned long long executed=0;int last=-1,finished=0;
    while(executed<limit && !finished){
        if(!w->count){PyErr_SetString(PyExc_RuntimeError,"No mediator has its required returns");return NULL;}
        if(cyclic){
            int index=0;
            while(index<w->count && w->ready[(w->head+index)%w->n]!=w->phase)index++;
            if(index==w->count){PyErr_SetString(PyExc_AssertionError,"Cyclic return is not enabled");return NULL;}
            /* Remove this enabled return, preserving the remaining queue. */
            for(int j=index;j>0;j--)w->ready[(w->head+j)%w->n]=w->ready[(w->head+j-1)%w->n];
            w->ready[w->head]=w->phase;
        }
        int at=w->ready[w->head];w->head=(w->head+1)%w->n;w->count--;w->queued[at]=0;
        int needed=w->active[at];
        for(int e=w->offset[at];e<w->offset[at+1];e++){
            Channel *c=&w->channels[w->reverse[e]];
            if(!c->count){PyErr_SetString(PyExc_AssertionError,"Unreturned prerequisite");return NULL;}
            int envelope=c->slots[c->head];c->head^=1;c->count--;w->scratch[e]=envelope;
            if(w->payload[envelope])needed=1;
        }
        PyObject *result=NULL,*outgoing=NULL;
        if(needed){
            PyObject *incoming=PyList_New(0);if(!incoming)return NULL;
            for(int e=w->offset[at];e<w->offset[at+1];e++){
                PyObject *messages=w->payload[w->scratch[e]];if(!messages)continue;
                for(Py_ssize_t j=0;j<PyList_GET_SIZE(messages);j++){
                    PyObject *pair=Py_BuildValue("iO",w->neighbor[e],PyList_GET_ITEM(messages,j));
                    if(!pair || PyList_Append(incoming,pair)<0){Py_XDECREF(pair);Py_DECREF(incoming);return NULL;}
                    Py_DECREF(pair);
                }
            }
            result=PyObject_CallFunction(callback,"iO",at,incoming);Py_DECREF(incoming);
            if(!result)return NULL;
            if(!PyTuple_Check(result) || PyTuple_GET_SIZE(result)!=3 || !PyDict_Check(PyTuple_GET_ITEM(result,0))){
                Py_DECREF(result);PyErr_SetString(PyExc_TypeError,"Exchange must return (outgoing, active, finished)");return NULL;
            }
            outgoing=PyTuple_GET_ITEM(result,0);
            int active=PyObject_IsTrue(PyTuple_GET_ITEM(result,1));finished=PyObject_IsTrue(PyTuple_GET_ITEM(result,2));
            if(active<0 || finished<0){Py_DECREF(result);return NULL;}w->active[at]=(unsigned char)active;
        }
        for(int e=w->offset[at];e<w->offset[at+1];e++){
            int envelope=w->scratch[e],old=w->resident[at];w->resident[at]=w->carrier[envelope];w->carrier[envelope]=old;
            PyObject *messages=NULL;
            if(outgoing){
                PyObject *key=PyLong_FromLong(w->neighbor[e]);if(!key){Py_DECREF(result);return NULL;}
                messages=PyDict_GetItemWithError(outgoing,key);Py_DECREF(key);
                if(PyErr_Occurred()){Py_DECREF(result);return NULL;}
                if(messages && !PyList_Check(messages)){Py_DECREF(result);PyErr_SetString(PyExc_TypeError,"Port payload must be a list");return NULL;}
                if(messages && !PyList_GET_SIZE(messages))messages=NULL;
                Py_XINCREF(messages);
            }
            Py_XDECREF(w->payload[envelope]);w->payload[envelope]=messages;
            Channel *c=&w->channels[e];
            if(c->count==2){Py_XDECREF(result);PyErr_SetString(PyExc_AssertionError,"Reciprocal FIFO capacity exceeded");return NULL;}
            c->slots[(c->head+c->count)%2]=envelope;c->count++;wake(w,w->neighbor[e]);
        }
        Py_XDECREF(result);w->observed[at]++;wake(w,at);last=at;executed++;
        if(cyclic)w->phase=(w->phase+1)%w->n;
        if(!(executed%16384) && PyErr_CheckSignals()<0)return NULL;
    }
    return Py_BuildValue("Kii",executed,last,finished);
}

static int is_quiet(Network *w){
    if(w->phase)return 0;
    for(int e=0;e<w->e;e++)if(w->channels[e].count!=1 || w->payload[e])return 0;
    return 1;
}

static PyObject *quiet(PyObject *self,PyObject *capsule){
    Network *w=PyCapsule_GetPointer(capsule,"period.ports");if(!w)return NULL;
    return PyBool_FromLong(is_quiet(w));
}

static PyObject *fold_quiet(PyObject *self,PyObject *args){
    PyObject *capsule,*cycles,*ready;unsigned long long count;
    if(!PyArg_ParseTuple(args,"OOOK",&capsule,&cycles,&ready,&count))return NULL;
    Network *w=PyCapsule_GetPointer(capsule,"period.ports");if(!w)return NULL;
    if(!is_quiet(w)){PyErr_SetString(PyExc_ValueError,"An active message cuts the relay form");return NULL;}
    if(!PyTuple_Check(cycles) || !PyTuple_Check(ready) || PyTuple_GET_SIZE(ready)!=w->n){
        PyErr_SetString(PyExc_ValueError,"Invalid compiled relay form");return NULL;
    }
    if(count>ULLONG_MAX/(unsigned long long)w->n){PyErr_SetString(PyExc_OverflowError,"Action count overflow");return NULL;}
    for(int i=0;i<w->n;i++)if(count>ULLONG_MAX-w->observed[i]){
        PyErr_SetString(PyExc_OverflowError,"Observed return count overflow");return NULL;
    }
    int size=w->n+w->e,*values=malloc(size*sizeof(int)),*after=malloc(size*sizeof(int));
    unsigned char *seen=calloc(size,sizeof(unsigned char));
    if(!values || !after || !seen){free(values);free(after);free(seen);return PyErr_NoMemory();}
    for(int i=0;i<w->n;i++)values[i]=w->resident[i];
    for(int e=0;e<w->e;e++)values[w->n+e]=w->carrier[w->channels[e].slots[w->channels[e].head]];
    int covered=0;
    for(Py_ssize_t c=0;c<PyTuple_GET_SIZE(cycles);c++){
        PyObject *cycle=PyTuple_GET_ITEM(cycles,c);
        if(!PyTuple_Check(cycle) || !PyTuple_GET_SIZE(cycle))goto invalid;
        Py_ssize_t length=PyTuple_GET_SIZE(cycle),shift=count%(unsigned long long)length;
        for(Py_ssize_t j=0;j<length;j++){
            long target=PyLong_AsLong(PyTuple_GET_ITEM(cycle,j));
            long source=PyLong_AsLong(PyTuple_GET_ITEM(cycle,(j+shift)%length));
            if(PyErr_Occurred() || target<0 || target>=size || source<0 || source>=size)goto invalid;
            if(seen[target])goto invalid;
            seen[target]=1;covered++;after[target]=values[source];
        }
    }
    if(covered!=size)goto invalid;
    for(int i=0;i<w->n;i++)seen[i]=0;
    for(int i=0;i<w->n;i++){
        long at=PyLong_AsLong(PyTuple_GET_ITEM(ready,i));
        if(PyErr_Occurred() || at<0 || at>=w->n || seen[at])goto invalid;
        seen[at]=1;values[i]=(int)at;
    }
    /* Commit only after every index and the reached quiet cut were checked. */
    for(int i=0;i<w->n;i++){
        w->resident[i]=after[i];w->observed[i]+=count;
        w->ready[i]=values[i];w->queued[i]=1;
    }
    for(int e=0;e<w->e;e++)w->carrier[w->channels[e].slots[w->channels[e].head]]=after[w->n+e];
    w->head=0;w->count=w->n;
    free(values);free(after);free(seen);
    return PyLong_FromUnsignedLongLong(count*(unsigned long long)w->n);
invalid:
    free(values);free(after);free(seen);
    if(!PyErr_Occurred())PyErr_SetString(PyExc_ValueError,"The relay form is not a complete permutation");
    return NULL;
}

static PyObject *snapshot(PyObject *self,PyObject *capsule){
    Network *w=PyCapsule_GetPointer(capsule,"period.ports");if(!w)return NULL;
    PyObject *residents=PyList_New(w->n),*counts=PyList_New(w->n),*channels=PyList_New(w->e),*ready=PyList_New(w->count);
    if(!residents || !counts || !channels || !ready){Py_XDECREF(residents);Py_XDECREF(counts);Py_XDECREF(channels);Py_XDECREF(ready);return NULL;}
    for(int a=0;a<w->n;a++){
        PyList_SET_ITEM(residents,a,PyLong_FromLong(w->resident[a]));PyList_SET_ITEM(counts,a,PyLong_FromUnsignedLongLong(w->observed[a]));
        for(int e=w->offset[a];e<w->offset[a+1];e++){
            Channel *c=&w->channels[e];PyObject *values=PyList_New(c->count);
            for(int j=0;j<c->count;j++){
                int envelope=c->slots[(c->head+j)%2];PyObject *payload=w->payload[envelope];
                if(!payload)payload=PyList_New(0);else Py_INCREF(payload);
                PyObject *item=Py_BuildValue("iO",w->carrier[envelope],payload);Py_DECREF(payload);PyList_SET_ITEM(values,j,item);
            }
            PyObject *row=Py_BuildValue("iiO",a,w->neighbor[e],values);Py_DECREF(values);PyList_SET_ITEM(channels,e,row);
        }
    }
    for(int j=0;j<w->count;j++)PyList_SET_ITEM(ready,j,PyLong_FromLong(w->ready[(w->head+j)%w->n]));
    PyObject *result=Py_BuildValue("OOOO",residents,counts,channels,ready);
    Py_DECREF(residents);Py_DECREF(counts);Py_DECREF(channels);Py_DECREF(ready);return result;
}

static PyMethodDef methods[]={ {"create",create,METH_VARARGS,"Create reciprocal resident periods"},
    {"run",run,METH_VARARGS,"Execute enabled local returns"},
    {"quiet",quiet,METH_O,"Check the reached payload-free causal word seam"},
    {"fold_quiet",fold_quiet,METH_VARARGS,"Apply the compiled owned relay action"},
    {"snapshot",snapshot,METH_O,"Read current owned participants and queues"},{NULL,NULL,0,NULL}};
static struct PyModuleDef module={PyModuleDef_HEAD_INIT,"_period_ports",NULL,-1,methods};
PyMODINIT_FUNC PyInit__period_ports(void){return PyModule_Create(&module);}
