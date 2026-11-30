"""Local phase dynamics; object mass is not an input to the evolution law.

Dimensionless units: signal speed c=1, background return frequency Omega*=1,
and coupling energy E*=1. A mesh approximates a continuum field; its spacing
is not a claimed fundamental lattice. State consists of relative phase and its
conjugate rate. Equivalent directed fields are r=(pi-phi_x)/2, l=(pi+phi_x)/2.
"""

from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class Grid:
    half_width: float = 100.0
    dx: float = 0.04

    @property
    def x(self):
        n = round(2 * self.half_width / self.dx)
        if not np.isclose(n * self.dx, 2 * self.half_width):
            raise ValueError("Domain length must be divisible by dx")
        return (np.arange(n) - n / 2) * self.dx


def breather(x, t, omega, velocity=0.0, phase=0.0, center=0.0):
    """Exact continuum initial data / independent oracle, never used by step()."""
    if not (0 < omega < 1 and abs(velocity) < 1):
        raise ValueError("Require 0 < omega < 1 and |velocity| < 1")
    eta = np.sqrt(1 - omega**2)
    gamma = 1 / np.sqrt(1 - velocity**2)
    relative = x - center
    angle = omega * gamma * (t - velocity * relative) + phase
    envelope = eta * gamma * (relative - velocity * t)
    sech = 1 / np.cosh(envelope)
    tangent = np.tanh(envelope)
    z = eta / omega * np.sin(angle) * sech
    zt = eta / omega * sech * gamma * (
        omega * np.cos(angle) + eta * velocity * np.sin(angle) * tangent)
    zx = eta / omega * sech * gamma * (
        -omega * velocity * np.cos(angle) - eta * np.sin(angle) * tangent)
    denominator = 1 + z**2
    return 4 * np.arctan(z), 4 * zt / denominator, 4 * zx / denominator


def gradient(phi, dx):
    return (np.roll(phi, -1) - np.roll(phi, 1)) / (2 * dx)


def acceleration(phi, dx, restoring=True):
    transport = (np.roll(phi, -1) - 2 * phi + np.roll(phi, 1)) / dx**2
    return transport - np.sin(phi) if restoring else transport


def step(phi, rate, dx, dt, restoring=True):
    """Nearest-neighbor velocity Verlet for the actual local field law."""
    half = rate + 0.5 * dt * acceleration(phi, dx, restoring)
    new_phi = phi + dt * half
    new_rate = half + 0.5 * dt * acceleration(new_phi, dx, restoring)
    return new_phi, new_rate


def density(phi, rate, dx, restoring=True):
    # Split each bond energy equally between its two endpoints.
    forward = (np.roll(phi, -1) - phi) / dx
    backward = (phi - np.roll(phi, 1)) / dx
    potential = 1 - np.cos(phi) if restoring else np.zeros_like(phi)
    return 0.5 * rate**2 + 0.25 * (forward**2 + backward**2) + potential


def measure(x, phi, rate, dx, restoring=True, core_radius=12.0):
    rho = density(phi, rate, dx, restoring)
    energy = float(np.sum(rho) * dx)
    momentum = float(-np.sum(rate * gradient(phi, dx)) * dx)
    center = float(np.sum(x * rho) * dx / energy)
    core = float(np.sum(rho[np.abs(x - center) < core_radius]) * dx / energy)
    # A shape observable, independent of energy/momentum and their balance law.
    # Follow the dominant localized lobe and exclude outgoing radiation. The
    # center wobbles within a cycle; recurrence_velocity samples the same phase.
    weight = phi**2 + rate**2
    peak = x[np.argmax(weight)]
    window = np.abs(x - peak) < core_radius
    shape_center = float(np.sum(x[window]*weight[window]) / np.sum(weight[window]))
    bound = np.abs(x - shape_center) < core_radius
    core_energy = float(np.sum(rho[bound]) * dx)
    core_momentum = float(-np.sum((rate * gradient(phi, dx))[bound]) * dx)
    signal = float(np.interp(shape_center, x, phi))
    return dict(energy=energy, momentum=momentum, center=center, core_fraction=core,
                shape_center=shape_center, core_energy=core_energy,
                core_momentum=core_momentum, central_phase=signal)


def simulate(grid, phi, rate, duration, *, dt_ratio=0.2, sample_every=10,
             restoring=True, record_field=False):
    """Advance only the local law; no breather frequency, mass or trajectory read."""
    dt = grid.dx * dt_ratio
    count = round(duration / dt)
    if not np.isclose(count * dt, duration):
        raise ValueError("Duration must be divisible by dt")
    x = grid.x
    phi, rate = np.array(phi, copy=True), np.array(rate, copy=True)
    samples = []
    fields = []
    for index in range(count + 1):
        if index % sample_every == 0 or index == count:
            samples.append(dict(time=index * dt, **measure(x, phi, rate, grid.dx, restoring)))
            if record_field:
                fields.append(phi.copy())
        if index < count:
            phi, rate = step(phi, rate, grid.dx, dt, restoring)
    data = {key: np.array([s[key] for s in samples]) for key in samples[0]}
    if record_field:
        data["field"] = np.array(fields)
    data["final_phi"], data["final_rate"] = phi, rate
    return data


def returns(times, signal, start=0.0):
    # Positive-slope zero crossings preserve the signed phase: |phi| halves it.
    crossings, intervals, fractions = [], [], []
    for i in range(len(signal) - 1):
        if signal[i] < 0 <= signal[i + 1]:
            fraction = -signal[i] / (signal[i + 1] - signal[i])
            crossing = times[i] + fraction * (times[i + 1] - times[i])
            if crossing >= start:
                crossings.append(crossing)
                intervals.append(i)
                fractions.append(fraction)
    if len(crossings) < 3:
        raise ValueError("At least three signed returns required")
    return np.array(crossings), np.array(intervals), np.array(fractions)


def measured_period(times, signal, start=0.0):
    crossings, _, _ = returns(times, signal, start)
    return float(np.mean(np.diff(crossings)))


def recurrence_velocity(data, start=0.0):
    times, indices, fractions = returns(data["time"], data["central_phase"], start)
    positions = data["shape_center"][indices] + fractions * (
        data["shape_center"][indices + 1] - data["shape_center"][indices])
    fit = np.polyfit(times, positions, 1)
    return dict(velocity=float(fit[0]), return_count=len(times),
                position_residual=float(np.max(np.abs(positions-np.polyval(fit,times)))))


def fitted_velocity(data, start=4.0):
    selected = data["time"] >= start
    return float(np.polyfit(data["time"][selected], data["center"][selected], 1)[0])
