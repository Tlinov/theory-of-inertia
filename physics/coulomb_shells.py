"""Regular polynomial solutions of the separated one-electron Coulomb equations."""
from fractions import Fraction


def radial_polynomial(n, angular):
    coefficients = [Fraction(1)]
    for j in range(n):
        following = coefficients[-1] * Fraction(j+angular+1-n, (j+1)*(j+2*angular+2))
        if not following:
            return coefficients
        coefficients.append(following)
    raise ValueError("the regular series did not close in the claimed shell")


def polar_polynomial(angular, order):
    degree = angular-abs(order)
    if degree < 0:
        raise ValueError("no regular polar polynomial")
    coefficients = [Fraction(0)]*degree + [Fraction(1), Fraction(0), Fraction(0)]
    for j in reversed(range(degree)):
        factor = (j+abs(order)-angular)*(j+abs(order)+angular+1)
        coefficients[j] = coefficients[j+2] * Fraction((j+1)*(j+2), factor)
    for j in range(degree+1):
        factor = (j+abs(order)-angular)*(j+abs(order)+angular+1)
        assert factor*coefficients[j] == (j+1)*(j+2)*coefficients[j+2]
    return coefficients[:degree+1]


def coulomb_experiment():
    shells = []
    for n in range(1, 5):
        modes = []
        for angular in range(n):
            radial = radial_polynomial(n, angular)
            for order in range(-angular, angular+1):
                polar = polar_polynomial(angular, order)
                modes.append((len(radial)-1, angular, order))
                assert len(polar)-1 + abs(order) == angular
        square = {(max(i, j), i-j) for i in range(n) for j in range(n)}
        assert {(angular, order) for _, angular, order in modes} == square
        assert all(r+angular+1 == n for r, angular, _ in modes)
        shells.append(len({(mode, sheet) for mode in modes for sheet in (False, True)}))
    return dict(capacities=shells, radial_3s=radial_polynomial(3, 0), polar_3d_m0=polar_polynomial(2, 0))
