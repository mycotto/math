"""Exact certificate for the Hilbert sphere retraction and displacement bounds.
Run with Python 3.8+ using only the standard library.
"""
from fractions import Fraction as F
from math import factorial, isqrt


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def round_up(value, scale):
    return F(ceil_fraction(value * scale), scale)


def sqrt_upper(value):
    scale = 10**7
    numerator = value.numerator * scale**2
    lower = isqrt(numerator // value.denominator)
    if lower**2 * value.denominator == numerator:
        return F(lower, scale)
    return F(lower + 1, scale)


def arctan_interval(x, terms):
    total = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(terms))
    other = total + (-1)**terms * x**(2*terms + 1) / (2*terms + 1)
    return min(total, other), max(total, other)


def pi_interval():
    a, b = arctan_interval(F(1, 5), 12)
    c, d = arctan_interval(F(1, 239), 4)
    return 16*a - 4*d, 16*b - 4*c


def trig_polynomials(t):
    sine, cosine = t, F(1)
    sine_term, cosine_term = t, F(1)
    minus_t_squared = -t*t
    for i in range(1, 11):
        cosine_term *= minus_t_squared / ((2*i-1)*(2*i))
        cosine += cosine_term
        if i < 10:
            sine_term *= minus_t_squared / ((2*i)*(2*i+1))
            sine += sine_term
    return sine, cosine


def certificate(scale, compare_from=None):
    pi_lower, pi_upper = pi_interval()
    terminal = F(31416, 10000)
    start = terminal / 2
    root_three_upper = F(1732051, 10**6)
    wirtinger_upper = F(243171, 10**5)
    assert pi_upper < terminal and root_three_upper**2 > 3
    assert wirtinger_upper * pi_lower**2 > 24
    step = F(1, scale)
    count = ceil_fraction(terminal * scale)
    # The sine and cosine polynomials have Taylor degree 20.
    remainder = F(22, 7)**21 / factorial(21)
    assert (count - 1) * step < F(22, 7)
    z = start
    worst_loss = start
    for j in range(count):
        sine, cosine = trig_polynomials(j * step)
        # Absolute sine and cosine are 1-Lipschitz. Round all bounds outwards.
        eps = remainder + step
        sin_bound = min(F(1), round_up(abs(sine) + eps, 10**8))
        cos_bound = min(F(1), round_up(abs(cosine) + eps, 10**8))
        pos_cos_bound = max(F(0), min(F(1), round_up(cosine + eps, 10**8)))
        angular = (cos_bound + root_three_upper * sin_bound)**2
        angular += wirtinger_upper * sin_bound**2
        denominator = z*z - angular
        assert denominator > 0
        slope = sqrt_upper(1 + 1/denominator)
        assert (slope*slope-1) * denominator >= 1
        old_z = z
        z += step * slope
        loss = z * pos_cos_bound
        worst_loss = max(worst_loss, loss)
        if compare_from is not None:
            # Bound the squared displacement against ((k+1)/(k+3))**2.
            # The coefficients below are in descending powers of k.
            a = 4 - 2 * loss
            b = 8 - 12 * loss + old_z**2
            c = 6 * old_z**2 - 18 * loss
            d = 9 * old_z**2
            k = compare_from
            assert a > 0 and 3*a*k + b > 0
            assert (3*a*k + 2*b)*k + c > 0
            assert ((a*k + b)*k + c)*k + d > 0
    return count, z, worst_loss


if __name__ == "__main__":
    coarse_count, coarse_length, _ = certificate(20)
    assert coarse_length < F(5215, 1000) and (F(5215, 1000) - 3)**2 < 5
    print("short certificate for Problem 9:", coarse_count, "cells,", coarse_length)
    count, length, loss = certificate(32768, compare_from=100)
    print("cells:", count)
    print("upper bound for z(pi):", length)
    print("upper bound for radial displacement loss:", loss)
    print("decimal upper bounds:", round_up(length, 10**6), round_up(loss, 10**6))
    assert length < F(5120785, 10**6)
    assert loss < F(1947961, 10**6)
    assert coarse_count == 63 and coarse_length == F(521490461, 10**8)
    assert count == 102944 and length == F(3277302201, 640000000)
    assert loss == F(15957694506040978991, 8192000000000000000)
