# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Natsuki Yamaguchi
"""Reference calculation in unbounded integers for a one-count rate limiter."""
from itertools import product

TOP = 2**32 - 1
BIAS = 2**31


def unsigned(value):
    """Reject booleans, fractional values and out-of-range integers."""
    if type(value) is not int or not 0 <= value <= TOP:
        raise ValueError("An unsigned 32-bit integer is required")
    return value


def encode(value):
    """Map one signed count to its offset-binary code."""
    if type(value) is not int or not -BIAS <= value < BIAS:
        raise ValueError("A signed 32-bit integer is required")
    return value + BIAS


def decode(code):
    return unsigned(code) - BIAS


def step(previous, target, rise, fall):
    """Project the target onto the permitted one-step interval."""
    x = unsigned(previous)
    low = x - int(unsigned(fall) > 0)
    high = x + int(unsigned(rise) > 0)
    return min(high, max(low, unsigned(target)))


def signed_step(previous, target, rise, fall):
    return decode(step(encode(previous), encode(target), rise, fall))


def trace(initial, commands):
    """Yield the initial state, then each updated code."""
    state = unsigned(initial)
    yield state
    for target, rise, fall in commands:
        state = step(state, target, rise, fall)
        yield state


def boundary_rows():
    """Each result row contains previous, target, both permissions and output."""
    points = (0, 1, 0xffff, 0x10000, BIAS - 1, BIAS, BIAS + 1, TOP - 1, TOP)
    for a, b, c, d in product(points, points, (0, 1), (0, TOP)):
        yield a, b, c, d, step(a, b, c, d)
    for i in range(32):
        bit = 1 << i
        for row in ((bit - 1, bit, bit, 0), (bit, bit - 1, 0, bit),
                    (0, TOP, bit, 0), (TOP, 0, 0, bit),
                    (bit, bit | 1, 0, bit), (TOP ^ bit, TOP ^ bit, bit, bit)):
            yield *row, step(*row)
    for start in range(0, 32, 4):
        for direction in (0, 1):
            for mask in range(8):
                x = (0x12345678 + start + mask) & TOP
                y = 0 if direction else TOP
                row = (x, y, (mask & 3) << start, (mask & 4) << start)
                yield *row, step(*row)
    for a, b in product((-BIAS, -32768, -1, 0, 32767, BIAS - 1), repeat=2):
        yield encode(a), encode(b), 2, 0x80000000, encode(signed_step(a, b, 2, 0x80000000))
