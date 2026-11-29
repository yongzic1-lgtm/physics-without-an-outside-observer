"""Audit one-end strengths and correlated sources on a single complete return.

Run python -I -B joint_source_inputs.py with mpmath and SymPy. No data files
are read. The six strengths are generated from the stated one-end source.
Three independent responses are then inverted at 420 decimal places. Every
moment on the 80 flags is evaluated over the rationals by Fourier reduction.
"""

from collections import Counter
from itertools import product
from math import comb

import mpmath as mp
import sympy as sp


LINES = tuple(range(5))
H, K, A, B, C = LINES
POINTS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
FLAGS = tuple(product(POINTS, LINES))
INDEX = {state: i for i, state in enumerate(FLAGS)}
F = (1 << H) | (1 << K)
SECOND = (1 << B) | (1 << C)


def move(x, j):
    return x ^ (31 ^ (1 << j))


def source_strengths():
    """Level factors, common scale equation and elementary charged pole."""
    a, nu, r = mp.mpf(5)/38, mp.mpf(9)/4000, mp.mpf(17)/37
    charge = mp.findroot(lambda z: z + a**5 + a**6 * (
        mp.mpf('1.5')/(4-z) + mp.mpf('.5')/(8-z)), -a**5)
    mass = 6*296+60 + mp.log(mp.mpf(5)/2)/6 + charge
    gaps = [mp.mpf(g)/4 for g in (1,1,1,2,2,3,16,17,18,19)]
    plus, minus = [mp.fsum(mp.exp(sign*nu*g) for g in gaps)/10
                   for sign in (1,-1)]
    discriminant = mp.sqrt((r-1)**2 + 4*8*r/15)
    modes = ((1+r-discriminant)/2, (1+r+discriminant)/2)
    def mismatch(y):
        return (6*mp.fsum(mp.log(8/(3+mp.sqrt(9+16*mp.exp(-m*y)))) for m in modes)
                - 38*(plus*minus)**(-mp.mpf(3)/2)/mass)
    scale = mp.findroot(mismatch, (mp.mpf('.01'), mp.mpf('.02')))
    mid = 3**5 * mp.exp(-mp.mpf(5)/2) * plus**(mp.mpf(1)/6)
    high = 3**(mp.mpf(5)/2) * mp.exp(mp.mpf(5)/4-5*nu/2)
    side = mp.mpf(3)/2
    upper = mp.mpf(295)/296 * mid*high
    return [scale*b for b in (r,1,mid,r*side**8*mid,upper,r*side**12*upper)], charge, mass


def transitions():
    own = {(0,j) for j in LINES} | {(move(0,H),H)}
    for src, (x,t) in enumerate(FLAGS):
        for j in LINES:
            if j == t:
                continue
            dst = INDEX[move(x,j),j]
            end = (x,t,j) == (0,K,H)
            whole = (6+int(j==H))*int((x,t) not in own)
            distant = int(x==F)-int(x==0)
            adjacent = int(x==F)-int(x==SECOND)
            yield src,dst,end,whole,distant,adjacent


def quotient_polynomials(rows):
    """Construct the two equitable quotients from all 320 actual turns."""
    w, z = sp.symbols('w z')
    mats = []
    for kind in ('turn','hold'):
        def block(state):
            x,t = state
            return (2*((x>>A)&1) if kind=='hold' else 0) + int(t==A)
        profiles = [Counter() for _ in FLAGS]
        for src,dst,*_ in rows:
            x,_ = FLAGS[src]
            _,j = FLAGS[dst]
            marked = (j==A) if kind=='turn' else (x>>A)&1
            profiles[src][block(FLAGS[dst]),int(marked)] += 1
        n = max(map(block,FLAGS)) + 1
        matrix = sp.zeros(n)
        for category in range(n):
            choices = [profiles[i] for i,state in enumerate(FLAGS) if block(state)==category]
            assert all(row == choices[0] for row in choices)
            for (col,power), count in choices[0].items():
                matrix[category,col] += count*w**power
        mats.append(matrix)
    polynomials = [sp.factor((z*sp.eye(m.rows)-m).det()) for m in mats]
    assert sp.expand(polynomials[0] - (z*(z-3)-4*w)) == 0
    assert sp.expand(polynomials[1] - (z**4-w*(3*z+4)*(3*z+4*w))) == 0


def invert_three(strengths):
    results = []
    for s in strengths:
        w = mp.exp(-s)
        rt = (3+mp.sqrt(9+16*w))/2
        # rho=w**(1/3) z keeps the positive root resolvable in the last row.
        u = w**(mp.mpf(1)/3)
        z = mp.findroot(lambda z: z**4-(3*z+4*u**2)*(3*u*z+4), 4)
        rh = u*z
        disc = mp.sqrt(mp.mpf('.75')**2-w)
        plus, minus = (mp.mpf('.75')+disc)/2, (mp.mpf('.75')-disc)/2
        # The stable positive inverse of the holding equation.
        d = rh**4/(3*rh+4)
        from_hold = 2*d/(3*rh+mp.sqrt(9*rh**2+16*d))
        reconstructed = [rt*(rt-3)/4, from_hold, 4*plus*minus]
        err = max(abs(value/w-1) for value in reconstructed)
        assert err < mp.mpf('1e-83')
        sigma = abs(plus)+abs(minus)
        assert mp.almosteq(sigma,max(mp.mpf('.75'),mp.sqrt(w)))
        results.append((s,rt,rh,sigma,err))
    norm = 3*mp.sqrt(results[0][3]*results[1][3])
    entering = [row[3]/norm for row in results]
    assert mp.almosteq(entering[0]*entering[1],mp.mpf(1)/9)
    for name,row,inc in zip(('k0','h0','h1','k1','h2','k2'),results,entering):
        print(name,*(mp.nstr(x,13) for x in (row[0],row[1]-3,row[2],inc,row[4])))


def character(mask, point):
    return (-1)**((mask & point).bit_count())


def killed_inverse(rows):
    """Fourier-resolve the free walk, then remove the specified turn.

    If D=4I-B, its group inverse G is diagonal in point characters. Killing
    transition i->j adds e_i e_j^T to D. Subtracting the row and column of G
    fixes the common mode and yields the inverse below. The integer product
    check certifies all 6,400 rational entries of the resulting matrix.
    """
    eye,ones = sp.eye(5),sp.ones(5)
    blocks = {}
    for mask in POINTS:
        if mask==0:
            blocks[mask] = (eye-ones/5)/5
        else:
            signs = sp.diag(*(character(mask,move(0,j)) for j in LINES))
            blocks[mask] = (4*eye-(ones-eye)*signs).inv()
    kernel = {x:sum((character(k,x)*v for k,v in blocks.items()), sp.zeros(5))/16
              for x in POINTS}
    green = sp.Matrix(80,80,lambda i,j:
                      kernel[FLAGS[i][0]^FLAGS[j][0]][FLAGS[i][1],FLAGS[j][1]])
    pre,post = INDEX[0,K],INDEX[move(0,H),H]
    one = sp.ones(80,1)
    inverse = green - green[:,pre]*one.T - one*green[post,:] + (1+green[post,pre])*one*one.T
    killed = sp.MutableSparseMatrix(4*sp.eye(80))
    for src,dst,terminal,*_ in rows:
        if not terminal:
            killed[src,dst] -= 1
    assert killed*inverse == sp.eye(80)
    return inverse,post


def excursion(rows, inverse, post, which, max_n, max_q):
    """First-step recursion for E[N^p Q^r] including the terminal step."""
    moments = {(0,0):sp.ones(80,1)}
    degrees = sorted(product(range(max_n+1),range(max_q+1)),key=sum)
    for p,r in degrees[1:]:
        smaller = [(i,j,comb(p,i)*comb(r,j)) for i in range(p+1) for j in range(r+1)
                   if 0<i+j<p+r]
        rhs = [0]*80
        for src,dst,end,n,far,near in rows:
            q = far if which=='distant' else near
            rhs[src] += n**p*q**r
            if not end:
                rhs[src] += sum(k*n**(p-i)*q**(r-j)*moments[i,j][dst] for i,j,k in smaller)
        moments[p,r] = inverse*sp.Matrix(rhs)
    return {key:vec[post] for key,vec in moments.items()}


def read_contact_word(word):
    initial=(F,A)
    state=initial
    turn=hold=sites=0
    for step,letter in enumerate(word):
        x,t=state
        j="hkabc".index(letter)
        assert j != t
        turn += int(j==H)
        hold += (x>>A)&1
        sites += int(x in (F,SECOND))
        state=move(x,j),j
        assert (state==initial) == (step+1==len(word))
    return turn,hold,sites


def weighted_adjacent_variance(turn_strength, hold_strength):
    """Adjacent-dipole variance between returns to e in the specified held wave.

    The Doob continuation is evaluated at its own positive root. The eight
    translations preserving the held site split the Poisson equation into
    ten-dimensional sectors. Only characters separating F and bc contribute.
    """
    reps=(0,move(0,H))
    tribe=lambda t: 0 if t==A else (1 if t==H else 2)
    def group(x,t):
        return 3*((x>>A)&1)+tribe(t)
    def weight(x,j):
        return mp.exp(-turn_strength*int(j==H)-hold_strength*((x>>A)&1))
    samples=[(x,t) for x in reps for t in (A,H,K)]
    base=mp.matrix(6)
    for row,(x,t) in enumerate(samples):
        for j in LINES:
            if j!=t:
                base[row,group(move(x,j),j)] += weight(x,j)
    roots,right=mp.eig(base)
    leading=max(range(6),key=lambda i:roots[i].real)
    rho=roots[leading].real
    amp=[right[i,leading].real for i in range(6)]
    def prob(x,t,j):
        return weight(x,j)*amp[group(move(x,j),j)]/(rho*amp[group(x,t)])
    transition=mp.matrix(6)
    for row,(x,t) in enumerate(samples):
        for j in LINES:
            if j!=t:
                transition[row,group(move(x,j),j)] += prob(x,t,j)
    assert max(abs(mp.fsum(transition[i,j] for j in range(6))-1) for i in range(6)) < mp.mpf('1e-45')
    pi=mp.lu_solve(mp.eye(6)-transition.T+mp.ones(6),mp.ones(6,1))
    def density(x,t):
        return pi[group(x,t)]/(8*(3 if tribe(t)==2 else 1))
    rate=density(0,K)*prob(0,K,H)
    group0=[x for x in POINTS if (x>>A)&1==0]
    masks={tuple(character(mask,x) for x in group0):mask for mask in POINTS}.values()
    states=tuple(product(range(2),LINES))
    difference=mp.matrix(5,1)
    for mask in masks:
        jump=character(mask,F)-character(mask,SECOND)
        if jump==0:
            continue
        propagator=mp.matrix(10)
        for row,(b,t) in enumerate(states):
            x=reps[b]
            for j in LINES:
                if t==j:
                    continue
                y=move(x,j)
                nb=(y>>A)&1
                propagator[row,5*nb+j] = prob(x,t,j)*character(mask,y^reps[nb])
        rhs=mp.matrix([jump*int(b==0) for b,t in states])
        u=mp.lu_solve(mp.eye(10)-propagator,rhs)
        for t in LINES:
            difference[t] += jump*u[t]/8
    # q(F)=+1, q(bc)=-1; density is the same on these two positions.
    variance=2*mp.fsum(density(F,t)*(difference[t]-1) for t in LINES)
    return variance/rate


def contact_effect():
    """Binary current effect on the physical sites of one edge direction."""
    size=len(POINTS)
    eye=sp.eye(size)
    adjacency=sp.zeros(size)
    exchange=sp.zeros(size)
    for origin,x in enumerate(POINTS):
        for j in LINES:
            target=POINTS.index(move(x,j))
            adjacency[origin,target]=1
            if j==A:
                exchange[origin,target]=1
    common=sp.ones(size)/size
    laplace=5*eye-adjacency
    fourier=sp.Matrix([[character(mask,x) for mask in POINTS] for x in POINTS])
    spectrum=[5-sum(character(mask,move(0,j)) for j in LINES) for mask in POINTS]
    diagonal=sp.diag(*(sp.Rational(1,z) if z else 0 for z in spectrum))
    regular=fourier*diagonal*fourier.T/size
    assert laplace*regular==eye-common and fourier.T*fourier==size*eye
    incidence=eye-exchange
    effect=incidence*regular*incidence
    rat=sp.Rational
    assert all(effect[i,i]==rat(3,8) for i in range(size))
    full=fourier.T*effect*fourier/size
    assert full.is_diagonal() and Counter(full.diagonal())=={0:8,rat(1,2):4,1:4}
    near,far=POINTS.index(F),POINTS.index(SECOND)
    assert effect[near,far]==-rat(3,8)
    for sign,expected in ((1,0),(-1,rat(3,4))):
        source=eye[:,near]+sign*eye[:,far]
        assert source.dot(effect*source)/source.dot(source)==expected
    # On every physical edge the signed exchange is real. A half-turn of
    # either end has a quarter-period relative phase. Positive real filters
    # on the ends preserve this phase, however different their strengths.
    u,v=sp.symbols('u v',real=True)
    compressed=rat(3,8)*sp.Matrix([[1,-1],[-1,1]])
    for i,x in enumerate(POINTS):
        j=POINTS.index(move(x,A))
        assert effect.extract([i,j],[i,j])==compressed
    for sign in (1,-1):
        ket=sp.Matrix([u,sign*sp.I*v])
        assert sp.expand((ket.H*compressed*ket)[0]-rat(3,8)*ket.dot(ket.conjugate()))==0
        signed_swap=sign*sp.Matrix([[0,1],[1,0]])
        half=(sp.eye(2)+sp.I*signed_swap)/sp.sqrt(2)
        assert sp.simplify(half**2-sp.I*signed_swap)==sp.zeros(2)
    return effect[near,near]


def main():
    mp.mp.dps=420
    strengths,pole,total=source_strengths()
    rows=list(transitions())
    quotient_polynomials(rows)
    print('end S rho_turn-3 rho_hold incoming max_relative_inversion_error')
    invert_three(strengths)
    inverse,post=killed_inverse(rows)
    far=excursion(rows,inverse,post,'distant',1,2)
    near=excursion(rows,inverse,post,'adjacent',0,2)
    rat=sp.Rational
    assert (far[1,0],far[0,1],far[0,2],near[0,1],near[0,2]) == (1836,0,rat(57,2),0,21)
    assert (far[1,1],far[1,2]) == (rat(9093,8),rat(33670423,320))
    cross=far[1,2]-far[1,0]*far[0,2]
    assert cross==rat(16926103,320)
    assert rat(1,5)+near[0,2]/120 == rat(3,8)
    assert contact_effect() == rat(1,5)+near[0,2]/120
    numerator = mp.mpf(int(far[0,2].p))/int(far[0,2].q)
    den=(4-pole)*(8-pole)
    a=mp.mpf(5)/38
    c,d=(mp.mpf(32)/5-2*pole)/den,4/(15*den)
    derivative=int(far[1,0])+mp.log(mp.mpf(5)/2)/6-a**5-a**6*(c+d*numerator)
    assert mp.almosteq(derivative,total)
    second=-2*a**6*d*mp.mpf(int(cross.p))/int(cross.q)
    words=('hkhkhaha','hkhahkha')
    counts=[read_contact_word(word) for word in words]
    assert counts==[(4,4,3),(4,4,2)]
    print('E[N], E[Q], E[Q^2], E[NQ], E[NQ^2], Cov(N,Q^2):',
          far[1,0],far[0,1],far[0,2],far[1,1],far[1,2],cross)
    print('Adjacent pair mean, variance and graph contact:',near[0,1],near[0,2],rat(1,5)+near[0,2]/120)
    print('Charged pole and shared first derivative:',mp.nstr(pole,19),mp.nstr(derivative,22))
    print('Shared minus separate second logarithmic derivative:',mp.nstr(second,18))
    for word,count in zip(words,counts):
        print(word,'side turns, held sites, receiving sites:',*count)

    with mp.workdps(60):
        s=strengths
        backgrounds=(('free',0,0),('ucc',s[0],2*s[3]),('scc side',s[2],2*s[3]),
                     ('scc complete',s[2],2*s[3]+s[2]),('ubb',s[0],2*s[4]),
                     ('sbb side',s[2],2*s[4]),('sbb complete',s[2],2*s[4]+s[2]))
        for name,turn,hold in backgrounds:
            value=weighted_adjacent_variance(turn,hold)
            if name=='free':
                assert abs(value-21)<mp.mpf('1e-50')
            else:
                assert value>23
            print(name,'adjacent occupation variance on this weighted return:',mp.nstr(value,19))


if __name__ == '__main__':
    main()

