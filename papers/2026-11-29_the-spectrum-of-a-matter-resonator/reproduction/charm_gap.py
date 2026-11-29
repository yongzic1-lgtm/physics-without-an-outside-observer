"""A bound for the light-member replacement in two identical heavy ends.

Run with Python 3 and NumPy. Inputs below are dimensionless outputs of the
supplied mass equations. Proton energy in MeV is used only for the comparison.
The direct quotient check is independent of the larger residual solver.
"""
import itertools
import math

import numpy as np


S = (0.005447266971964171, 0.011855816350745547, 0.23666168483805453)
CONTACT = (0.3338678071508036, 0.33279971513073586, 0.2974178102429427)
PROTON_MEV = 938.27208943
CHARM_STRENGTH = 2.7867962776374564


def locked_root(heavy, light):
    # 0 denotes the rider direction, 1 the held direction, and 2 the other three.
    states = list(itertools.product(range(2), range(3)))
    matrix = np.zeros((6,6))
    for i, (bit, previous) in enumerate(states):
        for direction, multiplicity in enumerate((1,1,3)):
            next_bit = bit ^ int(direction != 1)
            j = states.index((next_bit, direction))
            matrix[i,j] = (multiplicity - int(previous == direction)) * math.exp(
                -2*heavy*bit - light*int(direction == 0))
    return float(max(np.linalg.eigvals(matrix).real))


def gap(heavy):
    rider = math.log(locked_root(heavy,S[0])/locked_root(heavy,S[2]))
    return rider + (3/8)*(CONTACT[2]-CONTACT[0])


def main():
    contact = (3/8)*(CONTACT[2]-CONTACT[0])
    per_four = (S[2]-S[0])/4 + contact
    per_two = (S[2]-S[0])/2 + contact
    actual = gap(CHARM_STRENGTH)
    assert abs(actual-(3.885374109625976-3.859997946432259)) < 1e-13
    assert all(gap(h) <= per_four + 2e-13 for h in (0,0.2,1,2,4,8,15,24))
    for name, value in (("locked charm source",actual),("four equivalent directions",per_four),
                        ("no repeated direction",per_two)):
        print(f"{name:27s} {value:.12f} M   {value*PROTON_MEV:.8f} MeV")
    print("Measured gap, in M:",104.3/PROTON_MEV)
    # The log-convexity equality would require identical differences of mean
    # occupancy on every closed path. Translations of this five-turn circuit
    # violate that condition (held directions 2 and 3).
    counts = set()
    for start in range(32):
        if start.bit_count() % 2:
            continue
        point, difference = start, 0
        for direction in range(5):
            difference += ((point >> 2) & 1) - ((point >> 3) & 1)
            point ^= 31 ^ (1 << direction)
        assert point == start
        counts.add(difference)
    assert {-1,1} <= counts
    print("Five-step closed paths, differences of two colour counts:",sorted(counts))
    for label, strength in (("cc",CHARM_STRENGTH),("bb",12.761055269512758)):
        extra = math.log(locked_root(strength,S[2])/locked_root(strength+S[2]/2,S[2]))
        assert S[2]/3 < extra < S[2]/2
        print("Shared middle return",label,extra,extra*PROTON_MEV,"MeV")


if __name__ == "__main__":
    main()
