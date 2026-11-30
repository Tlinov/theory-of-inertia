#!/usr/bin/env python3
"""Prepare editable page objects from recorded results; does not publish."""
import json
from pathlib import Path
import uuid
import numpy as np
from render_body import metrics

ROOT = Path(__file__).resolve().parent


def color(hex):
    return dict(red=int(hex[1:3],16)/255,green=int(hex[3:5],16)/255,
                blue=int(hex[5:7],16)/255,alpha=1)


INK=color("#414B45"); GREEN=color("#507A63"); LIGHT=color("#CCD6CC"); RUST=color("#A76A50")
operations=[]


def text(x,y,w,value,size=17,tint=INK):
    operations.append(dict(kind="insert_text",text=value,fontFamily="handwritten",fontSize=size,
                           color=tint,frame=dict(x=x,y=y,width=w,height=size*2.6)))


def line(x1,y1,x2,y2,tint=GREEN,width=.9):
    operations.append(dict(kind="insert_line",start=dict(x=x1,y=y1),end=dict(x=x2,y=y2),
                           color=tint,lineWidth=width))


def main():
    text(55,30,1080,"ОБЪЁМНОЕ ТЕЛО ИЗ ПЕРИОДОВ",31)
    text(55,80,1080,"Совместный опыт calc / Maude · 3 ноября 2026",17,GREEN)
    line(55,120,1130,120)
    text(55,135,1080,"Один местный импульс вовлёк соседей в сохраняющийся общий ход.",22)
    text(55,173,1080,"Каждый участок хранит фазу и направленное продолжение. Форма получается из их взаимодействия.",17)
    text(55,222,510,"1. ОБЪЁМНАЯ СЕТЬ КОНТАКТОВ",20,GREEN)
    text(630,222,500,"2. ЧТО ДЕЛАЕТ КАЖДЫЙ УЧАСТОК",20,GREEN)
    for y,s in [(268,"Ход изменяет фазу, фаза определяет возврат."),
                (302,"Разность фаз соседей передаёт воздействие."),
                (336,"Сильное возбуждение меняет собственный темп."),
                (370,"Большая часть движения остаётся собранной."),
                (415,"25 циклов центрального участка за 4000 шагов."),
                (449,"Период: 7,75–7,80 единицы времени модели.")]:
        text(630,y,500,s,17)
    basis=np.asarray([[1,-1,0,0],[1,1,-2,0],[1,1,1,-3]],float)
    basis/=np.linalg.norm(basis,axis=1)[:,None]
    points=[np.zeros(4,dtype=int)]
    for i in range(4):
        for j in range(4):
            if i!=j:
                q=np.zeros(4,dtype=int); q[i]=1; q[j]=-1; points.append(q)
    screen=[]
    for q in points:
        p=basis@q
        screen.append((310+91*(.86*p[0]-.5*p[1]),356+70*(.25*p[0]+.43*p[1]-.86*p[2])))
    for i,q in enumerate(points):
        for j,r in enumerate(points[:i]):
            if np.abs(q-r).sum()==2:
                line(*screen[i],*screen[j],LIGHT,.7)
    for i,(x,y) in enumerate(screen):
        radius=8 if i==0 else 4
        operations.append(dict(kind="insert_shape",shape="ellipse",color=GREEN,fill=GREEN,lineWidth=.4,
                               frame=dict(x=x-radius,y=y-radius,width=2*radius,height=2*radius)))
    text(55,451,535,"Центр и 12 соседей. Рисунок — отображение сети.",15)
    line(55,500,1130,500,LIGHT)
    text(55,515,510,"3. СКОЛЬКО ЭНЕРГИИ ОСТАЛОСЬ",20,GREEN)
    text(630,515,500,"4. ПРОВЕРЕННЫЙ РЕЗУЛЬТАТ",20,GREEN)
    gx,gy,gw,gh=90,705,430,140
    line(gx,gy,gx+gw,gy); line(gx,gy,gx,gy-gh)
    for value in (0,50,100):
        y=gy-gh*value/100
        line(gx,y,gx+gw,y,LIGHT,.4)
        text(55,y-10,32,str(value),12)
    for value in (0,100,200):
        text(gx+gw*value/200-10,gy+6,50,str(value),12)
    for name,tint in (("point",GREEN),("point-linear",RUST),("point-tapped",INK)):
        times,rows=metrics(name)
        path=[dict(x=float(gx+gw*t/200),y=float(gy-gh*r[2])) for t,r in zip(times,rows)]
        operations.append(dict(kind="insert_ink",paths=[path],color=tint,lineWidth=1.2))
    text(95,746,470,"Зелёный: периоды. Коричневый: линейный контроль.",12)
    for y,s in [(562,"99,68% — в центральных 13 участках."),
                (596,"98,95% — после дополнительного удара."),
                (630,"22,62% — у линейного контроля."),
                (677,"Большая область и меньший шаг сохранили режим."),
                (711,"Общий угловой момент исходного режима: 0."),
                (745,"После удара максимум остался на прежнем месте.")]:
        text(630,y,500,s,16)
    text(55,790,1080,"Получено локализованное колеблющееся образование. Сеть и фазовый закон заданы; инерционная масса и гравитация не выведены.",12,GREEN)
    raw=Path('/tmp/nofield-body-page.json').read_text()
    page=json.loads(raw[raw.index('{'):])['structuredContent']
    assert len(operations)<=128
    request=dict(commandID=str(uuid.uuid4()).upper(),pageID=page['pageID'],
                 baseSnapshotID=page['baseSnapshotID'],actionName="Совместный опыт объёмного удержания",
                 operations=operations)
    target=ROOT/'results/nofield-content-request.json'
    target.write_text(json.dumps(request,ensure_ascii=False,indent=2))
    print('prepared',len(operations),'editable objects',target)


if __name__=='__main__': main()
