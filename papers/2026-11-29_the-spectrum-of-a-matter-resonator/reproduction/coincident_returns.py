"""Triple coincidences on the signed sixteen-point graph. NumPy and SciPy.

The two unitary extensions have identical prescribed one- and two-end steps.
A common-flag return compares complete inclusive sums of paths. The check
uses both the renewal compression and a direct evolution on 80^3 flags.
"""
from fractions import Fraction

import numpy as np
from scipy.sparse import csr_matrix


def scaled_step():
    eye = np.eye(16, dtype=np.int64)
    generators = []
    for bit in range(4):
        change = np.zeros_like(eye)
        for word in range(16):
            parity = (word & ((1 << bit) - 1)).bit_count() % 2
            change[word ^ (1 << bit), word] = 1 - 2 * parity
        generators.append(change)
    generators.append(generators[0] @ generators[1] @ generators[2] @ generators[3])
    reversal = np.zeros((80, 80), dtype=np.int64)
    for i, change in enumerate(generators):
        assert np.array_equal(change @ change, eye)
        for other in generators[:i]:
            assert not np.any(change @ other + other @ change)
        reversal[i::5,i::5] = change
    coin5 = np.kron(eye, 2*np.ones((5,5), dtype=np.int64)-5*np.eye(5, dtype=np.int64))
    out = reversal @ coin5
    assert np.array_equal(out.T @ out, 25*np.eye(80, dtype=np.int64))
    return out


def moments(step, maximum):
    identity = np.eye(len(step), dtype=np.int64)
    free = [identity]
    first = [0*identity]
    changed = [identity]
    power = identity
    for n in range(1, maximum+1):
        power = power @ step
        free.append(power**3)
        f = free[n].copy()
        for j in range(1,n):
            f -= first[j] @ free[n-j]
        first.append(f)
        changed.append(-sum(first[j] @ changed[n-j] for j in range(1,n+1)))
        assert np.all(free[n].diagonal() == free[n][0,0])
        assert np.all(changed[n].diagonal() == changed[n][0,0])
    return free, changed


def direct(step, sign, maximum):
    op = csr_matrix(step)
    shape = (80,80,80)
    value = np.zeros(shape, dtype=np.int64)
    value[0,0,0] = 1
    ix = np.arange(80)
    amplitude = [1]
    coincidence = [np.eye(80, dtype=np.int64)[:,0]]
    for _ in range(maximum):
        for k in range(3):
            moved = np.moveaxis(value, k, 0)
            value = np.moveaxis((op @ moved.reshape(80,-1)).reshape(shape), 0, k)
        value[ix,ix,ix] *= sign
        amplitude.append(int(value[0,0,0]))
        coincidence.append(value[ix,ix,ix].copy())
    return amplitude, coincidence


def spectral_witness(step):
    """Exact matrix element in a finite field, using an annihilator of the free walk."""
    prime = 1009
    modulus = lambda a: a % prime
    identity = np.eye(80, dtype=np.int64)
    norm_step = modulus(step * pow(5, -1, prime))
    free, first, changed = [identity], [0*identity], [identity]
    power = identity
    # x^2-1 and the quartics x^4 - 2 cos(2k theta) x^2 + 1
    coeffs = np.array([-1, 0, 1], dtype=np.int64)
    for numerator, denominator in ((-6,5),(-14,25),(234,125)):
        middle = -numerator * pow(denominator,-1,prime) % prime
        coeffs = modulus(np.convolve(coeffs,[1,0,middle,0,1]))
    for n in range(1,len(coeffs)):
        power = modulus(power @ norm_step)
        free.append(modulus(power**3))
        part = free[n].copy()
        for j in range(1,n):
            part -= first[j] @ free[n-j]
        first.append(modulus(part))
        changed.append(modulus(-sum(first[j] @ changed[n-j] for j in range(1,n+1))))
    witness = []
    for matrices in (free, changed):
        projected = modulus(sum(c*m for c,m in zip(coeffs,matrices)))
        assert np.all(projected.diagonal() == projected[0,0])
        witness.append(int(projected[0,0]))
    assert witness[0] == 0 and witness[1] != 0
    print("Annihilator, free and contact matrix elements mod",prime,":",*witness)
    return witness


def main():
    step = scaled_step()
    spectral_witness(step)
    maximum = 7
    free, changed = moments(step, maximum)
    differences = []
    for matrices, sign in ((free,1),(changed,-1)):
        numbers, columns = direct(step, sign, maximum)
        for n, mat in enumerate(matrices):
            assert np.array_equal(columns[n], mat[:,0])
            assert numbers[n] == mat[0,0]
    for n in range(1,maximum+1):
        r = Fraction(int(free[n][0,0]),125**n)
        s = Fraction(int(changed[n][0,0]),125**n)
        print(f"{n}: amplitudes {r}, {s}; unequal probabilities: {r*r != s*s}")
        if r*r != s*s:
            differences.append(n)
    assert differences
    n = differences[0]
    print("First distinct common-flag return probability:",n)
    for matrices in (free,changed):
        u = Fraction(int(matrices[n][0,0]),125**n)
        print(u*u, float(u*u))


if __name__ == "__main__":
    main()

