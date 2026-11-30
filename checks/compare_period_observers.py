"""Compare opposite causal clock protocols in the same interacting organization."""
from hashlib import sha256
from pathlib import Path
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from physics.run_contact_gravity import pair,manifest

before=manifest()
_,_,result=pair(reference='A',window=64)
assert before==manifest()
forward=json.loads((ROOT/'checks/evidence/periodic-executor/results.json').read_text())['pair_phases'][0]
a=next(row for row in forward['clocks']['readings'] if row['period']=='A')
c=next(row for row in result['clocks']['readings'] if row['period']=='C')
forward_bounds=[a['own_returns']/a['reference_interval_bounds'][1],a['own_returns']/a['reference_interval_bounds'][0]]
reciprocal_bounds=[c['reference_interval_bounds'][0]/c['own_returns'],c['reference_interval_bounds'][1]/c['own_returns']]
report=dict(reference_A=result,ratio_A_over_C_from_C=forward_bounds,
 ratio_A_over_C_from_A=reciprocal_bounds,
 causal_ranges_overlap=max(forward_bounds[0],reciprocal_bounds[0])<=min(forward_bounds[1],reciprocal_bounds[1]),
 source_sha256=before,observer_source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
 scope='Different finite causal windows in two runs of the same interacting organization; no assertion of a shared time coordinate')
(ROOT/'checks/evidence/periodic-executor/observer-comparison.json').write_text(json.dumps(report,indent=2)+'\n')
print({k:v for k,v in report.items() if k not in ('reference_A','source_sha256')},flush=True)
