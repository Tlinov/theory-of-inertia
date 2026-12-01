"""Clock offers, signed counterpair transfers and weak-field orbit measurements."""
from fractions import Fraction

from physics.echo_impedance import shell_classes

Q = Fraction


def port_offers(pairs, first=1):
    """Each counterpair gets both signs of service before the hand may advance."""
    if pairs < 0 or first not in (-1, 1):
        raise ValueError("invalid retained counterpairs")
    for _ in range(pairs):
        yield first
        yield -first
    yield 0  # the hand's own advance


def clock_interval(loads):
    return sum(1 for pairs in loads for _ in port_offers(pairs))


def transfer_readings(capacity, move, origin=0):
    """Transfer actual pairs between equally prepared rings, then run each hand."""
    if capacity <= 0 or capacity % 2:
        raise ValueError("two equally loaded clocks need an even positive inventory")
    if abs(move) > capacity//2:
        raise ValueError("the donating clock has too few counterpairs")
    owners = [(i+origin) % 2 for i in range(capacity)]
    donor = int(move < 0)
    remaining = abs(move)
    for i, owner in enumerate(owners):
        if remaining and owner == donor:
            owners[i] = 1-donor
            remaining -= 1
    assert remaining == 0
    return tuple(clock_interval(int(owner == side) for owner in owners) for side in (0,1))


def series_product(a, b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(3)]


def series_quotient(a, b):
    c = []
    for k in range(3):
        c.append(Q(a[k]-sum(c[i]*b[k-i] for i in range(k)), b[0]))
    return c


def orbit_readout(lapse, length):
    """Isotropic geodesic diagnostic. Series coefficients are in GM/r."""
    lapse_sq = series_product(lapse,lapse)
    length_sq = series_product(length,length)
    radial = series_quotient([1,0,0],lapse_sq)
    radial[0] -= 1
    return {"lapse": lapse, "length": length, "optical": series_quotient(length,lapse),
            "rest_radial": series_product(length_sq,radial)}


def reciprocal_clock_experiment():
    # A two-shell example from the existing three-channel graph. The potential
    # instrument counts displaced pairs per address independently of clock rates.
    layers = []
    combined = [1,0,0]
    flux_per_pair = Q(0)
    forward = reverse = Q(1)
    for r in (1,2):
        size = sum(count for _,count in shell_classes(r))
        neutral = transfer_readings(size,0)
        left,right = transfer_readings(size,1)
        lo,hi = transfer_readings(size,-1)
        assert (lo,hi) == (right,left)
        increments = (left-neutral[0],right-neutral[1])
        for move in range(-size//2,size//2+1):
            observed = transfer_readings(size,move)
            assert observed == tuple(n+move*s for n,s in zip(neutral,increments))
            assert all(transfer_readings(size,move,origin)==observed for origin in range(size))
        saturated = transfer_readings(size, size//2)
        assert saturated == (size, 3*size)
        layer_jet = series_quotient([neutral[0],increments[0],0],[neutral[1],increments[1],0])
        combined = series_product(combined,layer_jet)
        flux_per_pair += Q(2,size)
        forward *= Q(left,right)
        reverse *= Q(lo,hi)
        layers.append({"radius":r, "addresses":size, "neutral":neutral, "forward":(left,right),
                       "reverse":(lo,hi), "saturated":saturated, "signed_flux":Q(2,size)})
    # Change variable from actual number of transferred pairs to measured flux.
    lapse = [c / flux_per_pair**i for i,c in enumerate(combined)]
    assert forward * reverse == 1
    # Ordinary one-sided station: the same readings admit both a midpoint field
    # and a field normalized to the independently measured empty-ring interval.
    bare = clock_interval([0]*4)
    one_sided = []
    for occupied in range(5):
        loaded = clock_interval([1]*occupied+[0]*(4-occupied))
        mid = Q(2*(loaded-bare),loaded+bare)
        vac = Q(2*occupied,bare)
        assert Q(bare,loaded) == (2-mid)/(2+mid) == 1/(1+vac)
        one_sided.append((occupied,bare,loaded,mid,vac))
    linear_length = [1,1,0]
    two_hops = series_product([1,Q(1,2),0],[1,Q(1,2),0])
    orbits = {
        "echo": orbit_readout([1,-1,0],linear_length),
        "balanced_ports_linear_hop": orbit_readout(lapse,linear_length),
        "balanced_ports_double_hop": orbit_readout(lapse,two_hops),
        "one_sided_vacuum_flux": orbit_readout(series_quotient([1,0,0],[1,1,0]),linear_length),
        "Schwarzschild": orbit_readout(series_quotient([1,Q(-1,2),0],[1,Q(1,2),0]),two_hops),
    }
    one_ratio = (2-flux_per_pair)/(2+flux_per_pair)
    radial_checks = []
    for r in (2,4,8):
        discrete = sum(Q(1,sum(count for _,count in shell_classes(j))) for j in range(r,2*r))
        faces = Q(1,4*r-2)-Q(1,8*r-2)
        capacity = sum(count for _,count in shell_classes(r))
        assert 0 <= faces-discrete <= 3*faces/capacity
        radial_checks.append((r,discrete,faces,faces-discrete))
    diagnostic = {
        "layer_readings": layers, "net_flux":flux_per_pair, "net_rate":forward,
        "reverse_rate":reverse, "single_ratio_at_net_flux":one_ratio,
        "composition_difference":forward-one_ratio, "measured_clock_coefficients":lapse,
        "finite_shell_face_checks":radial_checks,
        "one_sided_readings_occupied_bare_loaded_midpoint_vacuum":one_sided,
    }
    return orbits, diagnostic
