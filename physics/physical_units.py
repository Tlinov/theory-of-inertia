"""Calibrate the conservative phase law to a long Josephson transmission line.

Input coefficients are independently measurable per-unit-length quantities.
The output mass is the translational inertial mass of a field excitation in
that line. The line's signal velocity is not the vacuum speed of light.
"""

from dataclasses import dataclass
import json
from math import isfinite, pi, sqrt
from pathlib import Path
import sys


# Exact SI definitions; https://www.nist.gov/si-redefinition/meet-constants
PLANCK = 6.62607015e-34
ELEMENTARY_CHARGE = 1.602176634e-19
PHASE_FLUX = PLANCK / (4*pi*ELEMENTARY_CHARGE)  # hbar / (2e), V s


@dataclass(frozen=True)
class JosephsonLine:
    capacitance_F_per_m: float
    inductance_H_per_m: float
    critical_current_A_per_m: float

    def __post_init__(self):
        if not all(isfinite(v) and v > 0 for v in (
                self.capacitance_F_per_m,self.inductance_H_per_m,
                self.critical_current_A_per_m)):
            raise ValueError("Line coefficients must be finite and positive")

    def scales(self):
        C,L,Ic=self.capacitance_F_per_m,self.inductance_H_per_m,self.critical_current_A_per_m
        c=1/sqrt(L*C)
        omega=sqrt(Ic/(C*PHASE_FLUX))
        length=c/omega
        energy=PHASE_FLUX*Ic*length
        return dict(signal_velocity_m_per_s=c,return_frequency_rad_per_s=omega,
                    length_scale_m=length,energy_scale_J=energy)

    def breather(self,frequency_ratio):
        if not 0 < frequency_ratio < 1:
            raise ValueError("Breather requires 0 < frequency ratio < 1")
        scales=self.scales()
        eta=sqrt(1-frequency_ratio**2)
        energy=16*scales["energy_scale_J"]*eta
        return dict(**scales,frequency_ratio=frequency_ratio,
                    full_return_period_s=2*pi/(frequency_ratio*scales["return_frequency_rad_per_s"]),
                    envelope_length_m=scales["length_scale_m"]/eta,
                    rest_energy_J=energy,
                    inertial_mass_kg=energy/scales["signal_velocity_m_per_s"]**2,
                    binding_energy_J=16*scales["energy_scale_J"]*(1-eta))


def from_config(path):
    config=json.loads(Path(path).read_text())
    line=JosephsonLine(**config["line"])
    return dict(input_provenance=config["provenance"],**line.breather(config["frequency_ratio"]))


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python -m physics.physical_units CALIBRATION.json")
    print(json.dumps(from_config(sys.argv[1]),indent=2))
