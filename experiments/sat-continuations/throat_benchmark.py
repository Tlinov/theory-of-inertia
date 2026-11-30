"""Fresh-process measurements of retained intersection profiles."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent


def manifest():
    return {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(ROOT.glob('*.py'))}


def worker(size):
    from composition import Compiler
    left=tuple(range(1,size+2))
    right=(-1,)+tuple(-v for v in range(size+2,2*size+2))
    compiler=Compiler(max_arity=3,max_profile_states=0)
    start=time.perf_counter()
    compiled=compiler.compile((left,right),keep=range(2,2*size+2))
    compiled_seconds=time.perf_counter()-start
    start=time.perf_counter()
    for a,b in ((False,False),(False,True),(True,False),(True,True)):
        state={v:a if v<size+2 else b for v in range(2,2*size+2)}
        assert compiled.accepts(state)==(a or not b)
        assert (compiled.extend(state) is not None)==(a or not b)
    opened=compiler.forms.query_states
    for _ in range(25):
        for a,b in ((False,False),(False,True),(True,False),(True,True)):
            state={v:a if v<size+2 else b for v in range(2,2*size+2)}
            assert compiled.accepts(state)==(a or not b)
            assert (compiled.extend(state) is not None)==(a or not b)
    reopened=compiler.forms.query_states-opened
    return dict(boundary_variables=2*size,count_domain_states=(size+1)**2,
                compile_seconds=compiled_seconds,query_seconds=time.perf_counter()-start,
                stats=compiled.stats,query_states=compiler.forms.query_states,
                peak_query_states=compiler.forms.peak_query_states,checked_boundaries=4,
                repeated_queries=100, repeated_query_reopenings=reopened,
                retained_query_hits=compiler.forms.retained_query_hits)


def main():
    if len(sys.argv)>1:
        print(json.dumps(worker(int(sys.argv[1]))))
        return
    before=manifest()
    rows=[]
    for size in (10,100,1000):
        result=subprocess.run([sys.executable,__file__,str(size)],check=True,capture_output=True,text=True,timeout=60)
        rows.append(json.loads(result.stdout))
    after=manifest()
    if before!=after: raise RuntimeError('Sources changed during benchmark')
    report=dict(passed=True,cases=rows,source_sha256=before,source_sha256_after=after,
                measurement='One fresh process per case; compilation and four boundary/witness queries timed separately')
    (ROOT/'evidence/throat-benchmarks.json').write_text(json.dumps(report,indent=2)+'\n')
    for row in rows:
        print(row['boundary_variables'],row['stats']['throat_forms'],row['stats']['dense_steps'],row['compile_seconds'])


if __name__=='__main__': main()
