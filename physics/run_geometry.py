"""Measure geometry from recurrent continuations and their local delay response."""

from collections import deque
import json
from pathlib import Path
import platform
import subprocess

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import NullFormatter
import numpy as np
import scipy
import sympy

from .continuum_geometry import (recurrent_orbit,dimension_observation,discover_return_relations,axis_response,
                              solve_delay,flux_observation,propagate_return_wave,retained_front_trace)
from .geometry_symbolic import verify as verify_symbolic,dimension_selector

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"checks/evidence/geometry"


def native_join_observation(left,right):
    executable=ROOT/"formal/.lake/build/bin/return_geometry"
    result=subprocess.run([str(executable),str(left-1),str(right-1)],check=True,text=True,capture_output=True)
    data=json.loads(result.stdout)
    successors=data["successors"]
    neighbors=[set() for _ in successors]
    for i,j in enumerate(successors):
        neighbors[i].add(j)
        neighbors[j].add(i)
    depths=[-1]*len(successors)
    depths[0]=0
    pending=deque([0])
    while pending:
        i=pending.popleft()
        for j in neighbors[i]:
            if depths[j]<0:
                depths[j]=depths[i]+1
                pending.append(j)
    shells=np.bincount(depths).tolist()
    return dict(left_period=left,right_period=right,joined_period=len(successors),shells=shells,
                actual_native_join_closes=data["closes"],
                shell_observation="Undirected reachability; reverse one-step latency is not asserted for the native executor",
                two_members_before_wrap=all(n==2 for n in shells[1:(len(successors)+1)//2]))


def verify():
    OUT.mkdir(parents=True,exist_ok=True)
    symbolic=verify_symbolic()
    joins=[native_join_observation(*pair) for pair in ((31,37),(131,137),(509,521))]
    # Identical numbers of recurrent generators and contact ports. Only their
    # actual continuation relations differ; neither measurement receives d.
    presentations=[("dependent",(1009,),((1,),(2,),(3,))),
                   ("one_relation",(1009,1009),((1,0),(0,1),(1,1))),
                   ("independent",(1009,)*3,((1,0,0),(0,1,0),(0,0,1)))]
    relations=[]
    for label,lengths,generators in presentations:
        domain=recurrent_orbit(lengths,18,generators)
        measured=dimension_observation(domain)
        discovered=discover_return_relations(domain)
        relations.append(dict(case=label,period_lengths=lengths,generators=generators,
                              root_ports=int(domain.adjacency[0].count_nonzero()),
                              **measured,**discovered))
    controls=[]
    for dimensions,radius in ((1,80),(2,60),(3,40),(4,24)):
        domain=recurrent_orbit((1009,)*dimensions,radius)
        field,residual=solve_delay(domain)
        measured=dimension_observation(domain)
        flux=flux_observation(domain,field)
        axis=axis_response(domain,field) if dimensions==3 else None
        controls.append(dict(independent_generators=dimensions,period_lengths=domain.period_lengths,
                             observation_radius=radius,states=len(domain.arrivals),
                             source_delay=float(field[0]),stationary_residual=residual,
                             axis_response=axis,**measured,**flux))
        print(f"return generators {dimensions}: states={len(domain.arrivals)}, "
              f"observed growth={measured['polynomial_growth_dimension']}, "
              f"gradient exponent={flux['measured_gradient_decay_exponent']:.8f}",flush=True)
    domain=recurrent_orbit((1009,)*3,12)
    wave=propagate_return_wave(domain,40)
    impulse=propagate_return_wave(domain,1500,impulse=True,abel=.98)
    retention=[retained_front_trace(domain,work,30) for work in (1,3,5)]
    # A gap is a substantive negative control: the old SG small-amplitude
    # channel has an onsite restoring term, so its remote flux is screened.
    larger=recurrent_orbit((1009,)*3,24)
    screened,_=solve_delay(larger,mass_squared=.05)
    screened_flux=flux_observation(larger,screened)
    degree=np.asarray(larger.adjacency.sum(axis=1)).ravel()
    screened_flux["sink_balance_error"]=max(abs(cut["total_flux"]+
        .05*np.dot(degree[larger.arrivals<=cut["radius"]],screened[larger.arrivals<=cut["radius"]])-1)
        for cut in screened_flux["cuts"])
    finite_response=[]
    for radius in (10,20,40):
        d=recurrent_orbit((1009,)*3,radius)
        field,_=solve_delay(d)
        finite_response.append(dict(boundary_radius=radius,source_delay=float(field[0])))
    selector=dimension_selector()
    checks={
        "actual_core_join_remains_a_cycle":all(j["actual_native_join_closes"] and j["two_members_before_wrap"] for j in joins),
        "same_port_count_different_geometry":all(r["root_ports"]==6 for r in relations) and
            [r["polynomial_growth_dimension"] for r in relations]==[1,2,3],
        "short_return_relations_reconstruct_growth":all(r["local_free_rank"]==r["polynomial_growth_dimension"] for r in relations),
        "independent_period_controls_growth":all(c["polynomial_growth_dimension"]==c["independent_generators"] for c in controls),
        "stationary_local_equation":max(c["stationary_residual"] for c in controls)<1e-10,
        "conserved_cut_flux":max(c["max_flux_balance_error"] for c in controls)<1e-8,
        "gradient_decay_follows_observed_dimension":all(abs(c["measured_gradient_decay_exponent"]-(c["polynomial_growth_dimension"]-1))<.04 for c in controls),
        "exact_finite_dependency_cone":wave["outside_causal_cone_max"]==impulse["outside_causal_cone_max"]==0,
        "exact_first_arrival":all(w["first_arrival_error"]==w["missing_arrivals"]==w["premature_arrivals"]==0
                                  and w["reached"]==w["expected_reached"] for w in (wave,impulse)),
        "return_wave_energy":max(wave["energy_relative_drift"],impulse["energy_relative_drift"])<1e-12,
        "retarded_response_matches_static_resolvent":impulse["retarded_sum_resolvent_error"]<1e-10,
        "internal_return_length_delays_arrival":all(r["max_arrival_error"]==r["missing_arrivals"]==r["premature_arrivals"]==0
            and r["observed_depth"]==min(11,30//r["work_per_return"]) for r in retention),
        "gap_screens_remote_response":screened_flux["sink_balance_error"]<1e-9 and
            all(b["total_flux"]<a["total_flux"] for a,b in zip(screened_flux["cuts"],screened_flux["cuts"][1:])) and
            screened_flux["cuts"][-1]["total_flux"]<.5*screened_flux["cuts"][0]["total_flux"],
        "conditional_isolated_stable_orbit_selects_three":[r["dimension"] for r in selector if r["selected"]]==[3],
    }
    report=dict(passed=all(checks.values()),checks=checks,symbolic=symbolic,
                native_join_counterfamily=joins,relation_reconstruction=relations,
                dimensional_controls=controls,local_wave=wave,retarded_impulse=impulse,
                retained_return_fronts=retention,screened_control=screened_flux,
                finite_boundary_observations=finite_response,conditional_dimension_selector=selector,
                conclusions=dict(distance_from_first_arrival=True,manual_logarithmic_distance_used=False,
                                 exact_causal_cone_of_declared_local_law=True,
                                 inverse_square_shell_average_in_three_dimensional_control=True,
                                 three_dimensions_selected_by_original_returns=False,
                                 topology_generated_by_new_autonomous_rule=False,
                                 physical_speed_in_SI_derived=False,
                                 physical_gravity_identified=False),
                assumptions=["Independent-generator relations are controlled inputs, not self-organization",
                             "The response law supplies both generator orientations as elementary local ports",
                             "The collective delay has a local gapless linear two-slice response",
                             "One response step is a completed local return; absolute duration is uncalibrated",
                             "Static point-source response uses zero boundary on a finite observation cut",
                             "Shell-mean flux is distinct from pointwise central force",
                             "The d=3 selector additionally requires an integer homogeneous continuum, isolated unscreened sources and stable spatial orbits"],
                runtime=dict(python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,sympy=sympy.__version__))
    plot(controls,relations,screened_flux)
    (OUT/"results.json").write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n")
    if not report["passed"]: raise AssertionError([k for k,v in checks.items() if not v])
    return report


def plot(controls,relations,screened):
    fig,axes=plt.subplots(1,3,figsize=(14,4),layout="constrained")
    for record in relations:
        axes[0].loglog(range(1,len(record["shells"])),record["shells"][1:],label=f"3 generators, rank {record['local_free_rank']}")
    axes[0].set(xlabel="First-arrival depth R",ylabel="Distinct states at R",title="Relations determine growth")
    for record in controls:
        cuts=record["cuts"][1:]
        axes[1].loglog([c["cut_midpoint"] for c in cuts],[c["mean_signed_gradient"] for c in cuts],
                       label=f"growth d={record['polynomial_growth_dimension']}")
    axes[1].set(xlabel="Cut depth R + 1/2",ylabel="Mean signed delay gradient",title="Local response, conserved flux")
    axes[1].set_xticks([2,5,10,20,50],labels=["2","5","10","20","50"])
    axes[1].xaxis.set_minor_formatter(NullFormatter())
    cuts=screened["cuts"]
    axes[2].semilogy([c["cut_midpoint"] for c in cuts],[c["total_flux"] for c in cuts],label="onsite gap")
    axes[2].axhline(1,color="black",ls="--",label="gapless")
    axes[2].set(xlabel="Cut depth R + 1/2",ylabel="Total outward gradient flux",title="Gap screens remote response")
    for ax in axes:
        ax.legend(fontsize=8)
        ax.grid(alpha=.2)
    for suffix in ("pdf","png"):
        fig.savefig(OUT/f"return-geometry.{suffix}",dpi=180)
    plt.close(fig)


if __name__=="__main__":
    verify()
