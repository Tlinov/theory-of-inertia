"""Read complete-return quantization while varying the causal observation window."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from physics.energy_period import EnergyPeriod
from physics.energy_network import EnergyNetwork
from physics.run_energy_returns import manifest


def main():
    before=manifest();observer=sha256(Path(__file__).read_bytes()).hexdigest();cases=[]
    for separation,window in ((80,17),(100,32),(120,48)):
        periods={n:EnergyPeriod.make(n,a,b) for n,a,b in [('A',12,12),('D',8,2),('C',12,12)]}
        report=EnergyNetwork(periods,{'A':0,'D':-30,'C':-separation},window=window,radius=3000,
            programs={'D':[('A',1,6)]}).run()
        clock=next(row for row in report['clocks'] if row['period']=='A')
        error=Fraction(clock['own_returns'])-Fraction(12,13)*Fraction(clock['radar_return_span'])
        cases.append(dict(observer_separation=separation,window=window,clock=clock,
            complete=report['completed'],body_reached_boundary=report['body_reached_boundary'],
            inventory=report['inventory'],whole_return_error=str(error)))
    stable=before==manifest() and observer==sha256(Path(__file__).read_bytes()).hexdigest()
    passed=stable and all(c['complete'] and not c['body_reached_boundary'] and
        c['inventory']['identities_preserved'] and abs(Fraction(c['whole_return_error']))<=1 for c in cases)
    result=dict(passed=passed,source_sha256=before,source_sha256_after=manifest(),
        observer_sources={str(Path(__file__).relative_to(ROOT)):observer},cases=cases,
        scope='Observed whole-return resolution in these three windows; not a universal error theorem')
    path=ROOT/'checks/evidence/energy-returns/clock-resolution.json'
    path.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('PASS' if passed else 'FAIL',[c['whole_return_error'] for c in cases])
    if not passed:raise SystemExit(1)


if __name__=='__main__':main()
