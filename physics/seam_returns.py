"""Literal conservative handovers that relocate one seam of a closed body."""


def relocate_seam(length):
    if length < 2:
        raise ValueError('The two-encounter seam needs at least two body participants')
    old,outside,helper=0,length,length+1
    residents=list(range(length+1))
    continuation=list(range(1,length))+[0,outside]
    carrier=helper
    trace=[]

    def encounter(a,b):
        residents[a],residents[b]=residents[b],residents[a]
        continuation[a],continuation[b]=continuation[b],continuation[a]
        trace.append(('encounter',a,b))

    def handover(site):
        nonlocal carrier
        residents[site],carrier=carrier,residents[site]
        trace.append(('handover',site))
        assert sorted([*residents,carrier])==list(range(length+2))

    encounter(old,outside)
    for site in [old,*range(length-1,0,-1),outside,old]:
        handover(site)
    assert carrier==helper
    encounter(length-1,old)
    for site in [outside,*range(1,length),outside]:
        handover(site)
    assert carrier==helper
    move=lambda x:outside if x==old else old if x==outside else x
    original=list(range(1,length))+[0,outside]
    assert all(continuation[move(i)]==move(original[i]) for i in range(length+1))
    assert all(residents[move(i)]==i for i in range(length+1))
    return dict(residents=residents,continuation=continuation,helper=carrier,trace=trace)
