from pathlib import Path
import base64
import datetime
import hashlib
import json
import re
import uuid

ROOT = Path(__file__).resolve().parent
NAME = 'Объёмное_тело_совместный_опыт'
pdf = (ROOT / (NAME + '.pdf')).read_bytes()
box = [float(x) for x in re.search(rb'/MediaBox\s*\[([^\]]+)\]', pdf).group(1).split()]
width, height = box[2]-box[0], box[3]-box[1]
digest = hashlib.sha256(pdf).hexdigest()
uid = lambda: str(uuid.uuid4()).upper()
book_id, page_id = uid(), uid()
now = (datetime.datetime.now(datetime.timezone.utc)-datetime.datetime(2001,1,1,tzinfo=datetime.timezone.utc)).total_seconds()
def color(h):
    return dict(red=int(h[1:3],16)/255,green=int(h[3:5],16)/255,blue=int(h[5:7],16)/255,alpha=1)
geometry = dict(widthMM=420,heightMM=297)
style = dict(kind='blank',spacingMM=5,marginsMM=dict(top=0,leading=0,bottom=0,trailing=0),lineWidthMM=.13,
             lineColor=color('#E7EAE4'),backgroundColor=color('#FDFCF7'))
notebook = dict(id=book_id,title='Объёмное тело: совместный опыт',pageOrder=[page_id],paperDefaults=style,
                geometry=geometry,coverColor=color('#507A63'),createdAt=now,modifiedAt=now,lastVisit=now,
                catalogState='active',generation=0)
page = dict(id=page_id,notebookID=book_id,geometry=geometry,paperStyle=style,revision=uid(),sequence=0,generation=0,
            catalogState='active',drawingData='',createdAt=now,modifiedAt=now,
            pdfPlacements=[dict(id=uid(),resourceID=digest,pageIndex=0,crop=dict(x=0,y=0,width=1,height=1),
                                transform=dict(a=1,b=0,c=0,d=1,tx=0,ty=0))])
resource = dict(id=digest,name=NAME+'.pdf',data=base64.b64encode(pdf).decode(),
                pages=[dict(cropBox=dict(x=box[0],y=box[1],width=width,height=height),rotation=0)])
archive = dict(formatVersion=5,exportedAt=now,notebook=notebook,pages=[page],discussions=[],messages=[],evidence=[],
               pdfResources=[resource],variants=[],variantSnapshots=[])
target = ROOT / (NAME+'.nofield')
target.write_text(json.dumps(archive,ensure_ascii=False,separators=(',',':')))
print(json.dumps(dict(file=str(target),pages=1,bytes=target.stat().st_size),ensure_ascii=False))
