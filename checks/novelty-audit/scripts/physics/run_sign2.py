import json,sys
sys.dont_write_bytecode=True
from wep_sign import *
for cls in (DirectReturnParticles,Flipped):
    print(json.dumps(go(cls,6,512,512,512,1024,True)),flush=True)
    for sep in (2,4,6):
        print(json.dumps(go(cls,sep,8,8,8,4096,False)),flush=True)
