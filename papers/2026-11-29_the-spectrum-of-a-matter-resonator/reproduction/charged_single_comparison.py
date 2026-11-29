"""The native end Gram, the six comparisons and the relative point current.

Run with SymPy and mpmath. The complete stationary ratio is tested in both
the Laplacian and the finite-multiplier coordinates, without fitting data.
"""
import sympy as S
import mpmath as mp


def actual_returns(max_length=8):
    h, k = 0, 1
    def turn_score(x, incoming, outgoing):
        own = x == 0 or (x == (31 ^ (1 << h)) and incoming == h)
        return 0 if own else 6 + (outgoing == h)
    points = [x for x in range(32) if x.bit_count()%2 == 0]
    weights = [turn_score(x,i,j) for x in points for i in range(5)
               for j in range(5) if j != i]
    assert [weights.count(v) for v in (0,6,7)] == [24,236,60]
    assert len(weights) == 320 and sum(weights) == 1836
    done, todo = set(), [(0,k)]
    while todo:
        x,i = todo.pop()
        if (x,i) in done:
            continue
        done.add((x,i))
        todo.extend((x^(31^(1<<j)),j) for j in range(5) if j!=i)
    assert len(done) == 80
    returns = []
    def continue_word(x, last, bits, sign, word, n):
        for new in range(5):
            if new == last:
                continue
            if x == 0 and last == k and new == h:
                assert bits in (0, 31)
                returns.append((word, sign, n))
                continue
            if len(word) == max_length:
                continue
            next_sign = sign*(-1)**((bits & ((1 << new)-1)).bit_count())
            continue_word(x ^ (31 ^ (1 << new)), new, bits ^ (1 << new),
                          next_sign, word+(new,), n+turn_score(x,last,new))
    continue_word(31^(1<<h), h, 1<<h, 1, (h,), 0)
    assert ((h,k,h,k), -1, 13) in returns
    assert all(len(word)>=4 for word,_,_ in returns)
    return returns


def main():
    pts = [x for x in range(32) if x.bit_count()%2 == 0]
    adj = S.Matrix(16,16,lambda i,j: int((pts[i]^pts[j]).bit_count()==4))
    Id, col = S.eye(16), S.ones(16,1)
    signed = S.zeros(16)
    for j in range(5):
        for i,xx in enumerate(pts):
            y = xx^(1<<j)
            dest = 31^y
            n = dest.bit_count()
            parity = (xx&((1<<j)-1)).bit_count()+n*(n-1)//2
            parity += sum((y>>a&1)*(dest>>b&1) for a in range(5) for b in range(a))
            signed[pts.index(dest),i] = (-1)**parity
    assert signed*signed == 5*Id and signed.applyfunc(abs) == adj
    # K(u)=(1+4u^2)I-uA is the point sum of nonbacktracking words.
    u = S.symbols('u')
    scalar = 1+4*u**2
    point_sum = S.Rational(1,5)+S.Rational(4,5)*(1-u**2)*scalar/(scalar**2-5*u**2)
    phi = S.factor(1-1/point_sum)
    assert phi == -16*u**4/(3*u**2+1)
    aper = -phi.subs(u,S.Rational(1,4))/S.Rational(2,5)
    assert aper == S.Rational(5,38)
    lap = 5*Id - adj
    oo = Id[:,0]
    f = Id[:,pts.index(3)]
    b = f-oo
    # Columns are the diagonal entries of I, -P and -4|Omega><Omega|, divided by 4.
    imP = S.Matrix([-1 if x.bit_count() in (0,4) else 1 for x in pts])
    W = S.Matrix.hstack(col, -imP, -4*oo)/4
    F = 4*W.T*W/5
    assert F == S.eye(3)-S.ones(3)/5
    raw_g = W*S.ones(3,1)
    g = (adj-Id)*oo/S.sqrt(6)
    assert raw_g/raw_g.norm() == g
    # Functional calculus on the range of W gives K = log(5/2) times this projector.
    P = g*g.T
    P0 = col*col.T/16
    P4 = (8*Id-lap)*(Id-P0)/4
    P8 = (lap-4*Id)*(Id-P0)/4
    assert P0+P4+P8 == Id
    assert (g.T*P0*g)[0] == S.Rational(1,6)
    assert P4*g == S.zeros(16,1)
    assert (g.T*P8*g)[0] == S.Rational(5,6)
    assert (b.T*P*b)[0] == S.Rational(1,6)
    assert (oo.T*P*oo)[0] == S.Rational(1,6)
    g8 = P8*g
    g8 /= g8.norm()
    assert [(b.T*M*b)[0] for M in (P4, P8-g8*g8.T, g8*g8.T)] == [
        S.Rational(3,2),S.Rational(3,10),S.Rational(1,5)]
    kc = (Id-P0)*P*(Id-P0)
    assert kc*lap == lap*kc
    assert (b.T*(3*P/5)*P0*(3*P/5)*b)[0] == S.Rational(1,100)
    frames = (adj-Id)/S.sqrt(6)
    signs = S.Matrix(16,6,lambda i,j: 1 if not j else (-1)**((pts[i]>>(j-1))&1))
    assert frames.T*frames == signs*signs.T/6
    assert 3*frames*frames.T/8 == P0+P8
    translations = []
    for j in range(5):
        flip = 31^(1<<j)
        trans = S.zeros(16)
        for i,point in enumerate(pts):
            trans[pts.index(point^flip),i] = 1
        action = S.diag(*[1 if k in (0,j+1) else -1 for k in range(6)])
        assert trans*signs == signs*action
        translations.append((S.eye(6)+action)/2)
    assert [5+(translations[0]*v).trace() for v in translations]==[7,6,6,6,6]
    x = S.symbols('x')
    cross = (g.T*(P0/(-x)+P4/(4-x)+P8/(8-x))*b)[0]
    assert S.simplify(cross-1/(S.sqrt(6)*(8-x)))==0
    print("The three end operators yield g=(A-I)o/sqrt(6),"
          " and g_x.g_y=(6-2|x+y|)/6.")
    print("The unit current at the own point and the two-ended current both"
          " have log volume log(5/2)/6.")
    print("Joint unnormalized current weights: (4,0) 3/2,"
          " (8,0) 3/10, (8,5log(5/2)/6) 1/5.")
    print("The complete second return exceeds one with the intermediate"
          " uniform component removed by exactly 1/100.")
    words = actual_returns()
    print("All", len(words), "actual first returns of the marked turn of at most"
          " eight letters act by a central Clifford sign; h,k,h,k has count 13.")
    mp.mp.dps=56
    a=mp.mpf(int(aper.p))/int(aper.q)
    h=lambda s:(14-2*s)/((4-s)*(8-s))
    t=mp.mpf(2)/5
    pole=mp.findroot(lambda s:s+a**5+a**6*h(s),-a**5)
    kstar=mp.mpf(5)/6*mp.log(mp.mpf(5)/2)
    probabilities=(mp.mpf(3)/4,mp.mpf(3)/20,mp.mpf(1)/10)
    readings=[-a**5+2*(k-a**6/(l-pole)) for l,k in ((4,0),(8,0),(8,kstar))]
    mean=sum(prob*r for prob,r in zip(probabilities,readings))
    variance=sum(prob*(r-mean)**2 for prob,r in zip(probabilities,readings))
    theta=mp.pi/(readings[2]-readings[1])
    visibility=abs(sum(prob*mp.exp(1j*theta*r) for prob,r in zip(probabilities,readings)))**2
    assert mp.almosteq(mean, -mp.log(t)/6+pole)
    assert abs(variance-mp.mpf(".209897473513619964"))<mp.mpf("1e-18")
    assert abs(visibility-mp.mpf(".639999999999732902"))<mp.mpf("1e-18")
    print("Conditional terminal readouts",*[mp.nstr(v,17) for v in readings])
    print("Conditional variance, squared characteristic modulus",
          mp.nstr(variance,18),mp.nstr(visibility,18))
    z=8/(5-pole+mp.sqrt((5-pole)**2-16))
    for name,delta in [('Laplacian coordinate',pole),('normalized log growth',3*mp.log(z))]:
        print(name,mp.nstr(delta,27),mp.nstr(1836-mp.log(t)/6+delta,27))


if __name__=='__main__':
    main()

