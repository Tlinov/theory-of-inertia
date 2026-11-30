import json,sys
sys.dont_write_bytecode=True
from wep_sign import *
keys=('MA','MB','sep','window','motion','inwardA','inwardB','holdsA','movesA','movesB','dist','returnsA','returnsB','labels_ok')
print('pinned: impulse delivered vs inertia of receiver and source')
for MA,MB in ((2,8),(8,8),(32,8),(128,8),(512,8),(8,2),(8,32),(8,128),(8,512)):
    r=go(DirectReturnParticles,4,MA,MB,8,4096,False)
    print(json.dumps({k:r[k] for k in keys}),flush=True)
print('free: receiver displacement in the field of a heavy source, same window')
for MA in (16,64,256,1024):
    r=go(DirectReturnParticles,6,MA,4096,8,4096,True)
    print(json.dumps({k:r[k] for k in keys}),flush=True)
