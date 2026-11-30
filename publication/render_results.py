"""Figures read completed experiments; collective transport is one event."""
from fractions import Fraction
import json
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT=Path(__file__).resolve().parents[1]


def separations(case):
    positions={name:list(at) for name,at in case['initial_sites'].items()}
    points=[(0,2)]
    moves=iter(case['movements'])
    for move in moves:
        batch=[move]
        if 'collective' in move:
            for _ in range(len(move['collective'])-1):
                other=next(moves)
                if (other['collective'],other['before'],other['after'])!=(move['collective'],move['before'],move['after']):
                    raise RuntimeError('Incomplete collective transfer record')
                batch.append(other)
        for item in batch:
            at=positions[item['body']]
            at[item['port'][0]]-=1;at[item['port'][1]]+=1
        if any(item['body'] in ('A','B') for item in batch):
            distance=sum(abs(a-b) for a,b in zip(positions['A'],positions['B']))//2
            points.append((len(points),distance))
    return points


def main():
    report=json.loads((ROOT/'checks/evidence/periodic-executor/results.json').read_text())
    fig,axs=plt.subplots(2,2,figsize=(10,7.2),layout='constrained')
    flux=report['geometry']['fine'];r=range(1,len(flux['mean_flux']))
    axs[0,0].loglog(r,[float(Fraction(flux['mean_flux'][i])) for i in r],'o-',label='Measured outgoing flux')
    axs[0,0].loglog(r,[1/(36*i*i) for i in r],'--',label='Asymptote 1/(36 R^2)')
    axs[0,0].set(xlabel='Contact depth R',ylabel='Flux per source return',title='A. Returned mediator fabric')
    axs[0,0].legend(fontsize=8)
    styles={0:dict(marker='o',markerfacecolor='none',markersize=7,zorder=5),
            2:dict(linestyle='--',linewidth=3,zorder=3),4:dict(linestyle=':',linewidth=2,zorder=4)}
    for case in report['pair_phases']:
        points=separations(case)
        axs[0,1].step(*zip(*points),where='post',label=f"Cut {case['initial_phase_cut']}/8",**styles[case['initial_phase_cut']])
    axs[0,1].set(xlabel='Completed transport events',ylabel='A/B contact distance',title='B. Phase-dependent contact')
    axs[0,1].legend(fontsize=8)
    labels=['A pair','B pair','A triple','B triple','D triple']
    readings=report['pair_phases'][0]['clocks']['readings']+report['triple']['clocks']['readings']
    axs[1,0].bar(labels,[row['own_returns'] for row in readings],color='#47765b')
    axs[1,0].axhline(64,color='#555',linestyle='--',label='64 emitted returns of C')
    axs[1,0].set(ylabel='Own returns between received marks',title='C. Causal clock observations')
    axs[1,0].legend(fontsize=8)
    group=report['collective']['result']['collective_work']['A+B']
    translation=float(Fraction(group['translation_work']))
    relative=float(Fraction(group['internal_work']))
    axs[1,1].bar(['Children'],[float(Fraction(group['retained_work']))],color='#668ca5',label='Retained child work')
    axs[1,1].bar(['Parent'],[translation],color='#47765b',label='Common transport')
    axs[1,1].bar(['Parent'],[relative],bottom=[translation],color='#c7ad79',label='Internal difference')
    axs[1,1].set(ylabel='Counted return work',title='D. Moving capture: 5/8 = 1/8 + 1/2',ylim=(0,.9))
    axs[1,1].legend(fontsize=8)
    for ax in axs.flat:ax.spines[['top','right']].set_visible(False)
    fig.savefig(ROOT/'publication/results.pdf')
    fig.savefig(ROOT/'publication/results.png',dpi=170)


if __name__=='__main__':main()
