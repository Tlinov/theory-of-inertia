"""Action, retained energy and internal frequency of one localized period."""

from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class RetainedPeriod:
    action: float

    def __post_init__(self):
        if not 0 < self.action < 8*np.pi:
            raise ValueError("Breather action must lie between 0 and 8*pi")

    @classmethod
    def from_frequency(cls, omega):
        if not 0 < omega < 1:
            raise ValueError("Isolated frequency must lie between 0 and 1")
        return cls(float(16*np.arccos(omega)))

    @property
    def energy(self):
        return float(16*np.sin(self.action/16))

    @property
    def frequency(self):
        return float(np.cos(self.action/16))
