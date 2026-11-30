"""Native evaluation of the unchanged local port return.

The readable executor remains the reference. Build products are keyed by
source and Python ABI. The native scheduler uses queue occupancy, never an
external evolution parameter, and calls Python at every live encounter.
"""
from collections import deque
from functools import lru_cache
from hashlib import sha256
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import sysconfig

from .causal_ports import Envelope


@lru_cache(maxsize=1)
def implementation():
    source=Path(__file__).with_suffix('.c')
    identity=sha256(source.read_bytes()+sys.version.encode()+sys.platform.encode()).hexdigest()[:24]
    directory=source.parent.parent/'.native'/identity
    binary=directory/('_period_ports'+sysconfig.get_config_var('EXT_SUFFIX'))
    if not binary.exists():
        directory.mkdir(parents=True,exist_ok=True)
        temporary=binary.with_name(binary.name+f'.{os.getpid()}.tmp')
        flags=['-O3','-std=c11','-Wall','-Wextra','-Wno-unused-parameter','-Wno-missing-field-initializers',
               '-shared','-fPIC','-I'+sysconfig.get_path('include')]
        if sys.platform=='darwin':flags+=['-undefined','dynamic_lookup']
        subprocess.run(['cc',*flags,str(source),'-o',str(temporary)],check=True,capture_output=True,text=True)
        os.replace(temporary,binary)
    spec=importlib.util.spec_from_file_location('_period_ports',binary)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class NativePorts:
    def __init__(self,graph,active,*,cyclic=False):
        self.graph=graph
        self.cyclic=cyclic
        self.phase=0
        self.form=None
        self.module=implementation()
        self.handle=self.module.create(graph.neighbors,tuple(active))
        self.identities=len(graph.addresses)+sum(map(len,graph.neighbors))

    def act(self,exchange):
        count,at,_=self.module.run(self.handle,exchange,1,self.cyclic)
        if self.cyclic:self.phase=(self.phase+count)%len(self.graph.addresses)
        return at

    def run(self,exchange,budget):
        count=self.module.run(self.handle,exchange,budget,self.cyclic)[0]
        if self.cyclic:self.phase=(self.phase+count)%len(self.graph.addresses)
        return count

    def quiet_seam(self):
        return self.cyclic and self.module.quiet(self.handle)

    def advance_quiet_rounds(self,count):
        if count < 0 or not self.quiet_seam():
            raise ValueError('A relay fold needs a reached payload-free whole word')
        if count == 0:return 0
        if self.form is None:
            from .cyclic_ports import RelayForm
            self.form=RelayForm.compile(self.graph)
        return self.module.fold_quiet(self.handle,self.form.cycles,self.form.ready_after,count)

    def snapshot(self):
        residents,counts,channels,ready=self.module.snapshot(self.handle)
        return dict(residents=residents,observed_returns=counts,ready=ready,
                    channels={(a,b):deque(Envelope(tag,payload) for tag,payload in values)
                              for a,b,values in channels})

    @property
    def channels(self):
        return self.snapshot()['channels']

    @property
    def residents(self):
        return self.snapshot()['residents']

    @property
    def observed_returns(self):
        return self.snapshot()['observed_returns']

    def inventory(self):
        state=self.snapshot()
        values=state['residents'][:]
        values.extend(e.carrier for q in state['channels'].values() for e in q)
        return sorted(values)==list(range(self.identities))

    def local_state(self,at):
        state=self.snapshot()
        return state['residents'][at],tuple((other,tuple(e.carrier for e in state['channels'][other,at]))
                                          for other in self.graph.neighbors[at])
