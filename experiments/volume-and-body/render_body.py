#!/usr/bin/env python3
"""Render recorded native measurements. This file contains no evolution law."""
import json
from fractions import Fraction
from pathlib import Path
import re
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.font_manager import FontProperties, fontManager

ROOT = Path(__file__).resolve().parent
FONT = "/Users/amir/Documents/projects/Nofield/Applications/iPad/Appearance/Fonts/NofieldHandWorld-Regular.ttf"
fontManager.addfont(FONT)
HAND = FontProperties(fname=FONT).get_name()
PAPER, INK, GREEN, RUST, LIGHT = "#FDFCF7", "#414B45", "#507A63", "#A76A50", "#CCD6CC"
plt.rcParams.update({"font.family": HAND, "font.size": 15, "text.color": INK,
                     "axes.labelcolor": INK, "xtick.color": INK, "ytick.color": INK,
                     "pdf.fonttype": 42, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.edgecolor": GREEN})


def recorded(name):
    meta = json.loads((ROOT / "results/body" / (name + "-latest.json")).read_text())
    return json.loads((ROOT / "results/body" / meta["file"]).read_text())


def metrics(name):
    data = recorded(name)
    text = data["observation"]["outcome"]["term"]["text"]
    rows = {}
    for match in re.findall(r"metric\(([^)]+)\)", text):
        values = match.split(", ")
        rows[int(values[0])] = [float(Fraction(v)) for v in values[1:]]
    ticks = sorted(rows)
    step = 26214 if name == "point-fine" else 52428
    return np.asarray(ticks) * step / 1048576, np.asarray([rows[t] for t in ticks])


def main():
    fig = plt.figure(figsize=(420 / 25.4, 297 / 25.4), facecolor=PAPER)
    fig.text(.055,.944,"ОБЪЁМНОЕ ТЕЛО ИЗ ПЕРИОДОВ",fontsize=29)
    fig.text(.055,.908,"Совместный опыт calc / Maude  ·  3 ноября 2026",fontsize=16,color=GREEN)
    fig.add_artist(plt.Line2D([.055,.945],[.89,.89],color=GREEN,lw=.8))
    fig.text(.055,.851,"Один локальный импульс вовлёк соседей в общий сохраняющийся ход.",fontsize=21)
    fig.text(.055,.814,"В модели нет отдельного объекта «тело»: его форму и удержание считываем из движения участков.",fontsize=16)

    fig.text(.055,.765,"1. КОНТАКТЫ И ВОЗНИКШАЯ ФОРМА",fontsize=18,color=GREEN)
    ax = fig.add_axes([.075,.485,.38,.255],projection="3d",facecolor=PAPER)
    state = recorded("point")["computation"]["last_state"]["text"]
    field = np.asarray([[int(a),int(p)] for a,p in re.findall(r"cell\((-?\d+), (-?\d+)\)",state)])
    sites=[]
    for i in range(125):
        x,y,z=i%5-2,(i//5)%5-2,i//25-2
        q=np.asarray([x,y,z,-x-y-z])
        if np.abs(q).sum() <= 2:
            sites.append((i,q))
    # An orthonormal drawing of the four-inventory sum-zero subspace.
    basis=np.asarray([[1,-1,0,0],[1,1,-2,0],[1,1,1,-3]],dtype=float)
    basis/=np.linalg.norm(basis,axis=1)[:,None]
    positions=np.asarray([basis@q for _,q in sites])
    for a,(_,qa) in enumerate(sites):
        for b,(_,qb) in enumerate(sites[:a]):
            if np.abs(qa-qb).sum()==2:
                ax.plot(*positions[[a,b]].T,color=LIGHT,lw=.65,zorder=0)
    activity=np.asarray([np.hypot(*field[i])/1048576 for i,_ in sites])
    ax.scatter(*positions.T,s=65+300*np.sqrt(activity),c=GREEN,alpha=.92,
               edgecolors=PAPER,linewidths=.8,depthshade=False)
    ax.view_init(elev=19,azim=31)
    ax.set_axis_off(); ax.set_box_aspect((1,1,1))
    fig.text(.055,.472,"Рисунок показывает центральные 13 участков и их контакты.",fontsize=14)
    fig.text(.055,.446,"Размещение — отображение сети обменов; метры здесь не заданы.",fontsize=14)

    fig.text(.55,.765,"2. ОДНО ЛОКАЛЬНОЕ ПРАВИЛО",fontsize=18,color=GREEN)
    for y,text in [(.714,"Участок хранит фазу и направленный ход."),
                   (.675,"Ход меняет фазу; фаза определяет возврат."),
                   (.636,"Разность фаз у соседей передаёт воздействие."),
                   (.575,"Сильное возбуждение меняет собственный темп."),
                   (.536,"В этом режиме основное движение удерживается."),
                   (.497,"Небольшая часть энергии уходит наружу.")]:
        fig.text(.55,y,text,fontsize=16)
    fig.text(.55,.458,"Возврат занимает 7,75–7,80 единицы времени модели.",fontsize=14)
    fig.text(.55,.431,"За 4000 шагов — 25 циклов центрального участка.",fontsize=14)

    fig.add_artist(plt.Line2D([.055,.945],[.415,.415],color=LIGHT,lw=.8))
    fig.text(.055,.379,"3. СОХРАНЯЕТСЯ ЛИ СОБРАННОЕ?",fontsize=18,color=GREEN)
    graph=fig.add_axes([.085,.16,.365,.185],facecolor=PAPER)
    for name,label,color,style in [("point","periodic",GREEN,"-"),
                                  ("point-linear","linear",RUST,"-"),
                                  ("point-tapped","after impulse",INK,"--")]:
        time,rows=metrics(name)
        graph.plot(time,100*rows[:,2],label=label,color=color,ls=style,lw=1.5)
    graph.set(xlim=(0,200),ylim=(0,105),ylabel="energy in 13 sites, %")
    fig.text(.25,.123,"model time",fontsize=12)
    graph.set_xticks([0,50,100,150,200]); graph.set_yticks([0,25,50,75,100])
    graph.grid(color=LIGHT,alpha=.65,lw=.5)
    graph.legend(frameon=False,fontsize=12,loc="lower left")

    fig.text(.55,.379,"4. РЕЗУЛЬТАТ ЕДИНОГО ОПЫТА",fontsize=18,color=GREEN)
    for y,text in [(.340,"99,68% энергии осталось в центральных 13 участках."),
                   (.303,"98,95% — после дополнительного местного удара."),
                   (.266,"22,62% — в линейном контроле с тем же импульсом."),
                   (.212,"Большая область и меньший шаг сохранили режим."),
                   (.175,"Измеренное суммарное закручивание исходного режима: 0."),
                   (.138,"После удара максимум остался в исходном месте.")]:
        fig.text(.55,y,text,fontsize=15)
    fig.add_artist(plt.Line2D([.055,.945],[.106,.106],color=GREEN,lw=.8))
    fig.text(.055,.078,"Получено: локализованное объёмное колеблющееся образование в одном исполняемом законе.",fontsize=16)
    fig.text(.055,.051,"Заданы закон фазового возврата и сеть контактов. Свободный перенос, инерционная масса и гравитация здесь не получены.",fontsize=13)
    fig.text(.055,.028,"Источник: localized-body.maude, body-analysis.maude и нативные расчёты.  Максимальное отклонение энергии на сохранённых срезах: 0,058%.",fontsize=11,color=GREEN)
    fig.savefig(ROOT / "Объёмное_тело_совместный_опыт.pdf",facecolor=PAPER)
    fig.savefig(ROOT / "Объёмное_тело_совместный_опыт.png",dpi=160,facecolor=PAPER)
    plt.close(fig)


if __name__ == "__main__":
    main()
