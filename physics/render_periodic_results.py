"""Plot an already completed discrete experiment; never drives its state."""
import json
from pathlib import Path
from fractions import Fraction

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def main():
    root=Path(__file__).resolve().parents[1]/'checks/evidence/periodic-executor'
    report=json.loads((root/'results.json').read_text())
    figure,panels=plt.subplots(2,2,figsize=(11,7.8),layout='constrained')
    axes=panels.ravel()
    flux=report['geometry']['fine']
    radius=list(range(1,len(flux['mean_flux'])+1))
    axes[0].loglog(radius,[float(Fraction(x)) for x in flux['mean_flux']],'o-',label='Directed cut flux')
    axes[0].loglog(radius,[float(Fraction(x)) for x in flux['mean_neighbor_difference']],'x--',label='Residence difference')
    axes[0].set(xlabel='Contact cut + 1',ylabel='Per returned source participant',title='Branched returns of mediators')
    axes[0].legend(fontsize=8)
    for case in report['pair_phases']:
        points=[(0,2)]
        positions={name:tuple(value) for name,value in case['initial_sites'].items()}
        for move in case['movements']:
            if move['body'] not in ('A','B'):
                continue
            # Exact port inventory is enough to observe separation here.
            before=positions[move['body']]
            after=list(before)
            after[move['port'][0]]-=1
            after[move['port'][1]]+=1
            positions[move['body']]=tuple(after)
            distance=sum(abs(a-b) for a,b in zip(positions['A'],positions['B']))//2
            points.append((len(points),distance))
        style={0:dict(marker='o',markersize=7,markerfacecolor='none',zorder=5),
               2:dict(linestyle='--',linewidth=3,zorder=3),
               4:dict(linestyle=':',linewidth=2,zorder=4)}[case['initial_phase_cut']]
        axes[1].step([p[0] for p in points],[p[1] for p in points],where='post',
                     label=f"Cut {case['initial_phase_cut']}/8",**style)
    axes[1].annotate('Captured at 0/8',(2,0),xytext=(4,1.4),
                     arrowprops={'arrowstyle':'->','color':'#444444'},fontsize=9)
    axes[1].set(xlabel='Observed body transfers',ylabel='Contact separation',title='Approach and phase encounter')
    axes[1].legend(fontsize=8)
    names=['A (pair)','B (pair)','A (triple)','B (triple)','D (triple)']
    values=[r['own_returns'] for r in report['pair_phases'][0]['clocks']['readings']]
    values += [r['own_returns'] for r in report['triple']['clocks']['readings']]
    axes[2].bar(names,values,color='#46765a')
    axes[2].axhline(64,color='#444444',linestyle='--',label='64 returns of C')
    axes[2].set(ylabel='Returns between received marks',title='Causal clock comparison')
    axes[2].tick_params(axis='x',rotation=25)
    axes[2].legend(fontsize=8)
    for case in report['work']['cases']:
        total=Fraction()
        points=[total]
        for row in case['admissions']:
            total+=Fraction(row['work'])
            points.append(total)
        label=f"M={case['children']}"+(' + braking' if case['brake'] else '')
        style=(dict(linestyle='--',markersize=4,zorder=3) if case['brake'] else
               dict(linestyle='-',markersize=8,markerfacecolor='none',zorder=4))
        axes[3].plot(range(len(points)),[float(x) for x in points],marker='o',label=label,**style)
    axes[3].set(xlabel='Actually admitted impulses',ylabel='Counted paired-passage work',title='Acceleration and reversible braking')
    axes[3].legend(fontsize=8)
    for axis in axes:
        axis.spines[['top','right']].set_visible(False)
    figure.savefig(root/'periodic-executor.pdf')
    figure.savefig(root/'periodic-executor.png',dpi=160)


if __name__=='__main__':
    main()
