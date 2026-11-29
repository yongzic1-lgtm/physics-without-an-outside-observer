"""Evaluate the 41 historical CXJ5 channel readings, G092 through G132.

Run python -B registered_widths.py [--out FILE] (NumPy and SciPy).
This program is self-contained. Internally the whole-system rest energy is one.
It uses the historical sixth-order clock for comparison with that register.
The measured catalogue and the archived register are not loaded. Validation
compares with historical *calculated* widths after all 41 outputs are evaluated.

The walk, spin sums, daughter lists, parent clocks, analytic continuation and
channel projections are from R345/CXJ5/widths.py. The lepton ratios are the
even-sector equations in R345/CXJ5/b16.py, lines 1001--1013. Row definitions
and inherited prescriptions are listed in R345/CXJ5/RESULT.md, sections
"One opening" and "Where the prescriptions enter"; historical use of data
is documented in SEAT_OP11/NOTE.md, sections 1--5 and 7, and R282/NOTE.md,
section 83.2. Widths are predictions conditional on those prescriptions.
"""

import argparse
import csv
import os
from pathlib import Path
from cmath import sqrt as csqrt
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import exp, expm1, factorial, log, log1p, pi, prod, sqrt

for library in ("MKL", "OPENBLAS", "OMP", "BLIS", "NUMEXPR"):
    os.environ[library + "_NUM_THREADS"] = "1"

import numpy as np
from scipy.integrate import dblquad
from scipy.linalg import eig
from scipy.optimize import brentq

def archived_scales():
    paulis = [np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    x,y,z = paulis
    gamma = [np.kron(x,np.eye(2)),np.kron(y,np.eye(2)),*(np.kron(z,s) for s in paulis)]
    L = np.eye(16)+sum(np.kron(g,g) for g in gamma)
    val,vec = np.linalg.eigh(L)
    O = vec[:,-1]
    turns = [(O.conj()@(L+np.kron(gamma[0],g))@O).real for g in gamma]
    # The grade on the sixteen, using the same end basis as the old comparison.
    basis = []
    for mask in points:
        word = np.eye(4,dtype=complex)
        for j,g in enumerate(gamma):
            if mask & (1<<j):
                word = word@g
        basis.append(np.kron(word,np.eye(4))@O)
    basis = np.column_stack(basis)
    lv = np.real(np.diag(basis.conj().T@L@basis))
    grades = np.array([v.bit_count() for v in points])
    pf,pl = np.diag(1.*(grades==2)),np.diag(1.*(grades==4))
    average = np.array([[(i==j)/sum(grades==i) for j in grades] for i in grades])
    g = -0.5*np.diag(np.log(abs(lv/val[-1]))) - 0.25*0.5*np.diag(lv)
    g += log(np.mean(np.exp(nu*np.array(spans))))/val[-1]*pf@average - 0.25*nu*2*pl
    odd10,odd5 = exp(np.trace(pf@g)),exp(np.trace(pl@g))
    base = prod(abs(lv[points.index((1<<i)|(1<<j))]/val[-1]) for i,j in combinations((2,3,4),2))**(-.5)
    pole = 1/(295/296)
    amounts = {"u":base*(pole*(17/37)), "d":base*pole, "s":base*(pole*odd10),
               "c":base*prod([pole,odd10,17/37,(1.5**(16/10))**5]), "b":base*(odd10*odd5)}
    edges = [(i,index[x^(31^(1<<d)),d],d) for i,(x,t) in enumerate(states) for d in range(5) if d!=t]
    keep = [(i,j,d) for i,j,d in edges if states[i][0] and states[i]!=(30,0)]
    w,l,r = eig(B,left=True,right=True)
    k = np.argmax(w.real)
    left,right = l[:,k].real,r[:,k].real
    left = left/(left@right)
    i0,j0,_ = edges[0]
    rate1 = left[j0]*right[i0]/w[k].real
    rate_all = sum(turns[d]*left[j]*right[i] for i,j,d in keep)/w[k].real
    added = -log(t0)/val[-1] - (5/38)**5 - b*(5/38)**6
    return (sum(turns[d] for i,j,d in keep)+added, rate_all/rate1+added,
            {q:m/amounts["d"] for q,m in amounts.items()})


def archived_alpha():
    words = 0.
    for i in range(1,60):
        z = 4*(1j/4)**i
        first = z**4/(16+3*z*z) if i%2 else z**4*(1+z)/(16-8*z-3*z*z-3*z**3)
        words += (H**i*first).real
    return (60/296)*f/(1-nu*H/(297+words))


# B[head,tail]. Bit indices h,k,a,b,c = 0,...,4. Points carry even masks.
points = [x for x in range(32) if x.bit_count()%2 == 0]
states = list(product(points,range(5)))
index = {p:i for i,p in enumerate(states)}
xmask = np.array([x for x,t in states])
last = np.array([t for x,t in states])
pop = np.array([x.bit_count() for x,t in states])
faces, lines = np.flatnonzero(pop==2), np.flatnonzero(pop==4)
B = np.zeros((80,80))
for i,(x,t) in enumerate(states):
    for d in range(5):
        if d != t:
            B[index[x^(31^(1<<d)),d],i] = 1

# Counts, the signed return, and the five grades; the clock carries the
# historical sixth-order term. All energies in the calculation use M = 1.
t0, back, back_i, b, f = 2/5, 1/19, 1/13, 7/16, 9/250
nu = f/16
spans = [abs(i-j)/4 for i,j in combinations((0,1,2,3,19),2)]
H = (np.mean(np.exp(nu*np.array(spans)))*np.mean(np.exp(-nu*np.array(spans))))**(-1.5)
alpha = archived_alpha()
Rp, lib_Rp, ratios = archived_scales()
Rn = (1/t0)**(5*(5/38)**4+4*(5/38)**10+10*(60/296)*b*(5/38)**6)
system = 1.0
unit = system/Rp
lib_system = unit*lib_Rp

# The even-place return is 1/28 (the inverse on the ten pairings).
# Successive log ratios solve b16's two grade equations on that place.
even_return = 1/28
log_mu_over_e = (10*log(sqrt(3)) - 2*9*even_return/4
                 + log(np.mean(np.exp(-nu*np.array(spans))))/6)
log_tau_over_mu = 5*log(sqrt(3)) + 2*4*even_return/4 + nu*np.mean(spans)
mu_mass = unit * exp(log_mu_over_e)
tau_mass = mu_mass * exp(log_tau_over_mu)
mass_pi = unit * sqrt(2*H*Rp/back)
contact = pi*alpha*system**2 / (16*(1 + alpha*b*back_i))
lam, slope, meet = system/3, 32/37, 8/15
face_clock, beta = 1/(1+b), 1/576
release, f_pi2, annih = 2/back_i/lib_system**2, lib_system**2*back_i/8, 0.75*back_i*lib_system
charges = dict(u=2/3, d=-1/3, s=-1/3, c=2/3, b=-1/3)


def ride(s):
    change = 8*expm1(-s)/(sqrt(9+16*exp(-s))+5)
    return -log1p(change/4)


def meeting(*levels):
    if not levels:
        return 0.
    v = np.diag(np.sqrt(levels))
    G = np.full((len(v),len(v)),sqrt(meet))
    np.fill_diagonal(G,1.)
    ladder = v@G@v
    return sum(ride(ev) for ev in np.linalg.eigvalsh(ladder))


def hold(s):
    return brentq(lambda x: x+np.logaddexp(x,log(3))+(x-s)
                  +np.logaddexp(x-s,log(3))-log(16), 0, max(1,s), xtol=2e-14)


sd = brentq(lambda s: meeting(ratios["u"]*s,s) - (mass_pi/system)**2/6,
            1e-6,1.,xtol=1e-18,rtol=1e-15)
S = {q: sd*v for q,v in ratios.items()}
rest = {q: system*hold(s) for q,s in S.items()}
sigma = {q: max(exp(-s/2),0.75) for q,s in S.items()}
phase = {q: max(0.,1-9*exp(s)/16) for q,s in S.items()}
normal = sqrt(sigma["u"]*sigma["d"])
nin = {q: lam*v/normal for q,v in sigma.items()}
nfull = {q: nin[q] if q in "ud" else lam*(sigma[q]+phase[q])/normal + rest[q] for q in S}
v_end = {q: lam/n for q,n in nfull.items()}


def walk(holds=(), rides=(), shared=False):
    depart = sum((s*((xmask>>q)&1) for q,s in holds), np.zeros(80))
    if shared and len(holds)==2:
        (i,s),(j,t) = holds
        depart -= min(s,t)*((pop==2) & ((xmask&(1<<i))!=0) & ((xmask&(1<<j))!=0))
    turn = sum((s*(last==q) for q,s in rides), np.zeros(80))
    return np.exp(-turn[:,None]-depart[None,:])*B


def top(A):
    return np.linalg.eigvals(A).real.max()


def residue(A):
    vals,left,right = eig(A,left=True,right=True)
    j = np.argmax(vals.real)
    l,r = left[:,j].real,right[:,j].real
    return vals[j].real, np.outer(r,l)/(l@r)


def face_root(A,u=0.25):
    # A_LL = 0 on this graph. The Schur complement reduces to two terms.
    return 1/top(u*A[np.ix_(faces,faces)] + u*u*A[np.ix_(faces,lines)]@A[np.ix_(lines,faces)])


y0 = face_root(B)
assert abs(y0 - (sqrt(313)-11)/6)<2e-14
free_face = system*sqrt(6*log(y0))


@lru_cache(None)
def colour(n, shared=True):
    A = walk(holds=[(i+2,S["s"]) for i in range(n)],shared=shared)
    _,P = residue(A)
    e = ((xmask==5)|(xmask==(5^30))).astype(float)
    zeta = 0. if n==0 else hold(S["s"]) if n==1 and not shared else log(4/top(A))
    return zeta, e@P@e/5


def regular(A):
    rho,P = residue(A)
    return np.linalg.inv(np.eye(80)-A/rho+P)-P,P,rho


def neutral_block():
    G,P,rho = regular(walk(holds=[(2,S["s"])]))
    G0,_,_ = regular(B)
    def leg(x):
        e = (xmask==x).astype(float)-(xmask==0)
        return (e@(G+P/2)@e-2)/(e@G0@e-2)
    cl = rho/4*leg(3)
    heavy = 6*system**2*meeting(S["s"],S["s"])*4/rho*leg(5)
    v = np.sqrt([cl,cl,meet/cl])
    return np.linalg.eigh(np.diag([mass_pi**2,mass_pi**2,heavy])+6*system**2*b/8*np.outer(v,v))


def terminal(s):
    A = walk(rides=[(2,s)])
    y = face_root(A)
    ix = np.flatnonzero(pop)
    face = pop[ix]==2
    Q = (1+(y-1)*face[:,None])*A[np.ix_(ix,ix)]/4
    _,P = residue(Q)
    keep = face & ((xmask[ix]&4)==0)
    return np.diag(P)[keep].mean()/np.trace(P@(face[:,None]*Q))


def memory_zero(s):
    history = [(x,p,t) for x in points for p in range(5) for t in range(5) if p!=t]
    idx = {v:i for i,v in enumerate(history)}
    A = np.zeros((320,320))
    signed = np.zeros_like(A)
    for tail,(x,p,t) in enumerate(history):
        for d in range(5):
            if d==t or (t==0 and d==p):
                continue
            g = 31^(1<<d)
            head = idx[x^g,t,d]
            swaps = sum(((g>>i)&1)*((x>>j)&1) for i in range(5) for j in range(i))
            A[head,tail],signed[head,tail] = 1,(-1)**swaps
    take = [idx[0,p,0] for p in range(1,5)]
    restricted = np.linalg.solve(np.eye(320)-signed/top(A),np.eye(320)[:,take])[take]
    j = beta*np.linalg.solve(restricted,np.ones(4)).mean()
    depart = np.array([exp(-s*(x&1)) for x,p,t in history])
    turn = np.array([1/(1+j) if t==0 else 1. for x,p,t in history])
    return log(4/top(turn[:,None]*A*depart[None,:]))


def pair_order(word):
    def key(pair):
        i,j = pair
        k = 3-i-j
        return v_end[word[k]]*abs(v_end[word[i]]-v_end[word[j]]), S[word[i]]+S[word[j]], pair
    i,j = min(combinations(range(3),2),key=key)
    return word[i]+word[j]+word[3-i-j]


def spin_amount(word,arrival=False):
    i,j,q = pair_order(word)
    amount = 0.
    for end,other in ((i,j),(j,i)):
        c = lam*5/32*v_end[end]*v_end[q]
        if q in "sc" and end!=q:
            c *= Rn
        if other=="s":
            n = (end+other).count("s")
            c *= exp(colour(n,False)[0]-colour(n-1,False)[0])
        if arrival and q in "cb" and "s" in (i,j):
            c = lam*5/32*(nin["s"]/rest[q] if end=="s" else v_end[end]*v_end[q])
            if q=="c":
                c *= Rn
        amount += c
    return amount


def sidepairs(w):
    return sum((a in "uc")==(c in "uc") for a,c in combinations(w,2))


@lru_cache(None)
def light_family(n,aligned):
    words = ["u"*(3-n-i)+"d"*i+"s"*n for i in range(4-n)]
    target = 3*b*system*exp(colour(n)[0])
    offsets = np.array([sidepairs(w)-sidepairs(words[0]) for w in words])
    if aligned:
        ref = np.full(len(words),target)
        rates = np.exp(np.arange(len(words))*(ride(S["d"])-ride(S["u"])))
        members = lambda base: np.sqrt((base*rates)**2+contact*offsets)
    else:
        ref = np.array([target-3*spin_amount(w) for w in words])
        rates = Rn**((1+n)*np.arange(len(words)))
        members = lambda base: base*rates+alpha*system/9*offsets
    # Register's revised trace, OLD_FUSED_ARTICLE.tex 2272.
    base = brentq(lambda z: np.mean(np.log(members(z)))-np.mean(np.log(ref)),
                  min(ref)*.5,max(ref)*1.5,xtol=max(ref)*1e-15)
    return dict(zip(words,members(base)))


@lru_cache(None)
def baryon(w,rec):
    n = w.count("s")
    if all(q in "uds" for q in w):
        if rec=="C" or (rec=="a" and n):
            return light_family(n,rec=="C")[w]
        if rec=="o":
            return system*Rn*t0**(-60/320)
        return system*(Rn if w=="udd" else 1.)
    i,j,q = pair_order(w)
    n = (i+j).count("s")
    ticks = 60 if rec=="o" and n==0 else 119
    e0 = system*Rn*t0**(-ticks/320) + rest[q]
    shift = -system**2/(ticks*(lam+rest[q]))
    if rec=="o":
        if n:
            shift -= system**2*(rest[q]/(lam+rest[q]))/(60*(lam+rest["s"]))
    else:
        if q=="b":
            shift -= lam*beta*face_clock
        if n:
            shift += colour(n)[1]*nfull["s"]
        shift -= 2*spin_amount(w)
        if rec=="C":
            shift += 3*spin_amount(w,True)
    return shift+e0


def ps_masses():
    result = {"p0":mass_pi, "p+":sqrt(mass_pi**2+contact)}
    load = {"p0":(mass_pi/system)**2/6,"p+":(mass_pi/system)**2/6}
    for k,q in (("k+","u"),("k0","d")):
        load[k] = meeting(S[q],S["s"])
        extra = (1+(1-f)**2)*contact if q=="u" else 0.
        result[k] = sqrt(6*system**2*load[k]+extra)
    count = system*t0**(-60/320)-lam
    zcol = (1+sqrt(1+4/72))/2
    for k,q in (("d0","u"),("d+","d")):
        raw = zcol*nin[q]
        load[k] = hold(S["c"]+S[q])
        result[k] = count+system*load[k]-3/8*raw
        if q=="d":
            result[k] += contact/(sqrt(raw**2+contact)+raw)
    result["hc"] = count+system*hold(2*S["c"])
    result["hb"] = count+system*memory_zero(2*S["b"])
    vals,U = neutral_block()
    result["n1"],result["n2"] = np.sqrt(vals[1:])
    return result,load,U


mass,load,U = ps_masses()


def face_shift(q):
    return log(face_root(walk(rides=[(0,S[q])]))/y0)


def vector_masses():
    out = {"v0":free_face,"v+":free_face,"vj":sqrt(free_face**2+6*system**2*b/64)}
    for k,qs in (("vk0","ds"),("vk+","us"),("vs","ss")):
        seq = [S["s"]]*qs.count("s")
        d = meeting(*seq) + (qs.count("d")-qs.count("u"))/2*(meeting(S["d"],*seq)-meeting(S["u"],*seq))
        out[k] = free_face + slope*6*system**2*d/(2*free_face)
    A = lambda q: np.exp(-S[q]*(last==2))[:,None]*B*np.exp(-S["c"]*((xmask>>4)&1))[None,:]
    _,P = residue(A("d"))
    e = ((xmask==17)|(xmask==30)).astype(float)
    shift = ((log(4/top(A("d")))-hold(S["c"]))-(log(4/top(A("u")))-hold(S["c"])))/2
    out["vd"] = free_face+rest["c"]+nin["d"]*(e@P@e)/5+3/8*alpha*system+slope*6*system**2*shift/(2*free_face)
    for k,q in (("vc","c"),("vb","b")):
        s = 2*S[q]
        root = face_root(walk(holds=[(0,s)]),exp(hold(s))/4)
        out[k] = 29/28*system*sqrt(6*log(root))+system*hold(s)+lam*(1+1/72)*exp(-s/2)/4
    return out


mass.update(vector_masses())
term_d = terminal(S["c"])/terminal(0.)

# The end projectors. Word symbols are internal indices into the five strengths.
flavours = "udscb"
pauli = [np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
eye2 = np.eye(2)
def tensor(*factors):
    out = np.array([1.])
    for factor in factors:
        out = np.kron(out,factor)
    return out


spins = [[tensor(*(v if j==i else eye2 for j in range(3))) for v in pauli] for i in range(3)]
key = np.zeros((8,8),complex)
for axis in range(3):
    pair = (spins[0][axis]+spins[1][axis])/2
    total = pair + spins[2][axis]/2
    key += total@total + 10*pair@pair
eigs,V = np.linalg.eigh(key)
basis3 = {r:V[:,abs(eigs-val)<1e-8] for r,val in (("o",.75),("a",20.75),("C",23.75))}
fock = list(combinations_with_replacement(range(10),3))
fock_index = {a:i for i,a in enumerate(fock)}


@lru_cache(None)
def triple(w,rec):
    w = pair_order(w)
    q = [flavours.index(s) for s in w]
    divisor = prod(factorial(w.count(s)) for s in set(w))
    embed = np.zeros((220,8))
    for i,sp in enumerate(product((0,1),repeat=3)):
        a = tuple(sorted(2*x+s for x,s in zip(q,sp)))
        embed[fock_index[a],i] = sqrt(prod(factorial(a.count(v)) for v in set(a))/divisor)
    return embed@basis3[rec]


def dyad(i,j):
    a = np.zeros((5,5))
    a[i,j] = 1
    return a


diags = [dyad(i,i) for i in range(5)]
flav = {name:dyad(*ij) for name,ij in {"p+":(0,1),"k+":(0,2),"k0":(1,2),
                                        "d+":(3,1),"d0":(3,0),"vd":(3,1)}.items()}
flav["v+"] = flav["p+"]
flav["vk0"],flav["vk+"],flav["vs"] = flav["k0"],flav["k+"],diags[2]
flav["p0"] = flav["v0"] = (diags[0]-diags[1])/sqrt(2)
flav["vj"] = (diags[0]+diags[1])/sqrt(2)
flav["n1"] = sum(U[i,1]*diags[i] for i in range(3))
for name in ("p+","k+","k0","v+"):
    flav[name+"~"],mass[name+"~"] = flav[name].T,mass[name]
    if name in load:
        load[name+"~"] = load[name]


@lru_cache(None)
def baryon_emitter(e):
    a = sqrt(2)*flav[e].T
    ops = []
    for s in pauli:
        single = np.kron(a,s)
        lifted = np.zeros((220,220),complex)
        for t,word in enumerate(fock):
            for old in set(word):
                left = list(word)
                left.remove(old)
                for new in np.flatnonzero(single[:,old]):
                    target = tuple(sorted(left+[new]))
                    lifted[fock_index[target],t] += single[new,old]*sqrt(word.count(old)*(left.count(new)+1))
        ops.append(lifted)
    return ops


sigma_denom = {q:nin[q] for q in "uds"}
# Time sources add to the identity. The Pauli source opens the end's own square.
face_return = (13/128)/(1-alpha*b)**2
def end_current(q):
    e0 = sigma_denom[q]
    shift = lam*face_return
    if q=="s":
        shift += lam*phase[q]/normal+rest[q]
    z0 = shift+e0
    h = 1.5e-3*z0*z0/(2*abs(charges[q])*system)
    def response(step):
        dz = 2*charges[q]*system*step
        return ((shift+sqrt(e0*e0+dz))-(shift+sqrt(e0*e0-dz)))/(2*step)
    return (4*response(h/2)-response(h))/(6*system)


currents = np.diag([end_current(q) if q in "uds" else 0. for q in flavours])
singlet = np.array([[0,1],[-1,0]])/sqrt(2)
triplet = [np.diag([1,0]),pauli[0]/sqrt(2),np.diag([0,1])]


@lru_cache(None)
def meson_weight(p,e,r):
    if e=="ph":
        a,anti = currents,-currents
    else:
        a,anti = sqrt(2)*flav[e].T,sqrt(2)*flav[e]
    left = np.vdot(flav[r],a@flav[p])
    right = np.vdot(flav[r],flav[p]@anti.T)
    rem = triplet if r.startswith("v") else [singlet]
    return sum(abs(np.vdot(bra,left*s@ket + right*ket@s.T))**2
               for s in pauli for ket in triplet for bra in rem)/3


def k_of(z,a,b):
    k = csqrt((z*z-(a+b)**2)*(z*z-(a-b)**2))/(2*z)
    return -k if k.real<0 else k


def sinc(k):
    return np.sinc(k/(lib_system*pi))


def line_width(z,m,a,b,clock,roles):
    # Each role is (emitted mass, remainder mass, weight * receiver terminal, emitted load).
    if z.imag==0 and z.real<=a+b:
        return 0.
    k = k_of(z,a,b)
    shape = 1 if z==m else ((m/z)*sinc(k)/sinc(k_of(m,a,b)))**2
    own = sum(w*exp(-load_e)*(z*z+r*r-e*e)/(2*z*z) for e,r,w,load_e in roles)/len(roles)
    return release*k**3/(6*pi)*exp(-3*clock)*own*shape


# Receiver word + record, emitted two-end state. Charge conjugation transposes a state.
BARYON_ROWS = {
    92:("uud","C",[("uud","a","p0"),("udd","a","p+")]),
    93:("uus","C",[("uds","o","p+"),("uus","a","p0"),("uds","a","p+")]),
    94:("uds","C",[("uds","o","p0"),("dds","a","p+"),("uus","a","p+~")]),
    95:("dds","C",[("uds","o","p+~"),("dds","a","p0"),("uds","a","p+~")]),
    96:("uss","C",[("uss","a","p0"),("dss","a","p+")]),
    97:("dss","C",[("dss","a","p0"),("uss","a","p+~")]),
}
for i,w,rec,e in [(98,"uuc","a","p+"),(99,"udc","a","p0"),(100,"ddc","a","p+~"),
                  (101,"uuc","C","p+"),(102,"udc","C","p0"),(103,"ddc","C","p+~"),
                  (106,"uub","a","p+"),(107,"ddb","a","p+~"),(108,"uub","C","p+"),(109,"ddb","C","p+~")]:
    BARYON_ROWS[i] = w,rec,[("ud"+w[-1],"o",e)]
for i,w,e,other in [(104,"usc","p+","dsc"),(105,"dsc","p+~","usc"),
                    (110,"usb","p+","dsb"),(111,"dsb","p+~","usb")]:
    BARYON_ROWS[i] = w,"C",[(w,"o","p0"),(other,"o",e)]
BARYON_ROWS[112] = "uus","C",BARYON_ROWS[93][2][:1]
BARYON_ROWS[113] = "uus","C",BARYON_ROWS[93][2][1:]


def baryon_row(i):
    w,rec,channels = BARYON_ROWS[i]
    parent = baryon(w,rec)
    A = triple(w,rec)
    clock = colour(w.count("s"))[0] if all(q in "uds" for q in w) else sum(ride(S[q]) for q in w if q not in "ud")
    terms = []
    for daughter,r,e in channels:
        R = triple(daughter,r)
        weight = sum(np.linalg.norm(R.conj().T@op@A)**2 for op in baryon_emitter(e))/A.shape[1]
        a,bm = mass[e],baryon(daughter,r)
        terms.append(line_width(parent,parent,a,bm,clock,[(a,bm,weight,load[e])]).real)
    return sum(terms)


CHANNELS = {"v0":[("p+","p+~")], "v+":[("p0","p+")],
            "vk0":[("p0","k0"),("p+~","k+")], "vk+":[("p0","k+"),("p+","k0")],
            "vs":[("k0","k0~"),("k+","k+~")], "vd":[("p0","d+"),("p+","d0")]}
sender = {"v0":0., "v+":0., "vk0":face_shift("s"), "vk+":face_shift("s"),
          "vs":2*face_shift("s"), "vd":face_shift("c")}


def meson_line(p,z,m):
    result = 0.
    for a,bm in CHANNELS[p]:
        admissible = [(a,bm)] if p=="vd" else [(a,bm),(bm,a)]
        roles = [(mass[e],mass[r],meson_weight(p,e,r)*(term_d if p=="vd" else 1.),load[e]) for e,r in admissible]
        result += line_width(z,m,mass[a],mass[bm],sender[p],roles)
    return result


def photon(p,r,z,m):
    if z.imag==0 and z.real<=mass[r]:
        return 0.
    k = (z*z-mass[r]**2)/(2*z)
    k0 = (m*m-mass[r]**2)/(2*m)
    shape = 1. if z==m else ((m/z)*sinc(k)/sinc(k0))**2
    return 4*alpha/3*k**3*meson_weight(p,"ph",r)*(1+mass[r]**2/z**2)/2*shape


def lepton(z,m):
    x = (m/z)**2
    return 4*pi/3*alpha**2*annih*(1+2*x)*np.sqrt(1-4*x+0j)


def rho_total(p,z,m):
    total = meson_line(p,z,m)
    if p=="v+":
        return total+photon(p,"p+",z,m)
    return total+photon(p,"p0",z,m)+photon(p,"n1",z,m)+(lepton(z,unit)+lepton(z,mu_mass))/2


def pole(m,gamma):
    z = complex(m)
    for k in range(1,9):
        def residual(z):
            return (z-m)*(z+m)+1j*(k/8)*z*gamma(z,m)
        for _ in range(50):
            h = m*1e-8
            dz = residual(z)/((residual(z+h)-residual(z-h))/(2*h))
            z -= dz
            if abs(dz)<1e-14*m:
                break
    assert abs(residual(z))/m**2 < 1e-12
    return z


def bw_root(p):
    gamma = lambda z,m: rho_total(p,z,m)
    return brentq(lambda m: (pole(m,gamma)**2).real-free_face**2,free_face,free_face*1.2,xtol=free_face*1e-14)


bw = {p:bw_root(p) for p in ("v0","v+")}
bw["v+~"] = bw["v+"]


def three_body():
    parent = mass["vj"]
    names = ("p+","p+~","p0")
    masses = [mass[k] for k in names]
    a,bm,c = masses
    contrib = []
    for i,receiver in enumerate(("v+~","v+","v0")):
        e = names[i]
        pair = [masses[j] for j in range(3) if j!=i]
        r = bw[receiver]
        p = receiver.rstrip("~")
        er = (parent**2 + r*r - mass[e]**2)/(2*parent)
        gp2 = release*meson_weight("vj",e,receiver)*er/parent*exp(-load[e])
        kr = k_of(r,*pair).real
        gr2 = r*r*meson_line(p,r,r).real/(kr**3/(6*pi))
        norm = 2*sqrt(gp2*gr2)/(sinc(kr)*sinc(k_of(parent,r,mass[e])))
        contrib.append((p,r,pair,mass[e],norm))
    def limits(sac):
        x = sqrt(sac)
        ec = (sac-a*a+c*c)/(2*x)
        eb = (parent**2-sac-bm*bm)/(2*x)
        pc,pb = sqrt(max(0.,ec**2-c*c)),sqrt(max(0.,eb**2-bm*bm))
        return (ec+eb)**2-(pc+pb)**2,(ec+eb)**2-(pc-pb)**2
    def integrand(sbc,sac):
        sab = parent**2+sum(m*m for m in masses)-sac-sbc
        ea = (parent**2+a*a-sbc)/(2*parent)
        eb = (parent**2+bm*bm-sac)/(2*parent)
        area = max(0.,(ea**2-a*a)*(eb**2-bm*bm)-(ea*eb-(sab-a*a-bm*bm)/2)**2)
        amp = 0j
        for s,(p,r,pair,me,norm) in zip((sbc,sac,sab),contrib):
            x = sqrt(s)
            amp += norm*sinc(k_of(x,*pair))*sinc(k_of(parent,x,me))/(r*r-s-1j*x*rho_total(p,x,r).real)
        return parent**2*area*abs(amp)**2/3
    integral,_ = dblquad(integrand,(a+c)**2,(parent-bm)**2,
                         lambda s:limits(s)[0],lambda s:limits(s)[1],epsabs=0,epsrel=1e-7)
    return integral/((2*pi)**3*32*parent**3)


def gg_head(z,q):
    return (4*pi*alpha*charges[q]**2*lib_system)**2/(32*pi*z)


def gg_ride():
    iv = np.array([1.,-1,0])/sqrt(2)
    nv = np.array([1.,1,0])/sqrt(2)
    legs = np.outer(iv,iv)+sqrt(slope)*np.outer(nv,nv)+np.diag([0.,0.,sqrt(lam/nfull["s"])])
    j = legs@(3*sqrt(2)*np.array([charges[q]**2 for q in "uds"]))
    amplitudes = [1., U[:,1]@j, U[:,2]@j]
    return [alpha**2*m**3*a**2/(64*pi**3*f_pi2) for m,a in zip((mass_pi,mass["n1"],mass["n2"]),amplitudes)]


def standing(q,vector):
    name = ("v" if vector else "h")+q
    r = bw["v0"] if vector else mass_pi
    responses = 1/np.linalg.eigvalsh(40*np.eye(3)-4*np.ones((3,3)))
    face_sum = sum((1+1/sqrt(1+4*x))/2 for x in responses)
    strength = lib_system**2*3**1.5*(beta*face_sum if vector else 1.)
    def gamma(z,m):
        col = strength*(1-4*r**2/z**2)**(2.5 if vector else 1.5)/(16*pi*z)
        if not vector:
            return col+gg_head(z,q)
        n = 2 if q=="c" else 10/3
        pairs = lepton(z,unit)+(1+n)*lepton(z,mu_mass)
        if q=="b":
            pairs += lepton(z,tau_mass)
        return col+charges[q]**2*pairs
    return pole(mass[name],gamma)


def compute():
    values = {i:baryon_row(i) for i in BARYON_ROWS}
    for i,p in ((114,"v0"),(115,"v+"),(116,"vk0"),(117,"vk+"),(118,"vs"),(120,"vk+")):
        m = bw.get(p,mass[p])
        values[i] = meson_line(p,m,m).real
    values[119] = -2*pole(mass["vd"],lambda z,m:meson_line("vd",z,m)).imag
    values[121],values[122] = three_body(),photon("vj","p0",mass["vj"],mass["vj"])
    values[123],values[124],values[125] = gg_ride()
    vc,vb,hc,hb = [standing(q,vec) for vec in (True,False) for q in "cb"]
    values[126],values[127] = [(charges[q]**2*lepton(z.real,unit)).real for z,q in ((vc,"c"),(vb,"b"))]
    values[128] = gg_head(hc.real,"c")
    for i,z in enumerate((vc,vb,hc,hb),129):
        values[i] = -2*z.imag
    assert set(values)==set(range(92,133))
    return values


# Historical identifiers and inherited prescription labels.
ROW_LABELS = {
    92: ('Δ⁺ → Nπ', 'line, family, record'),
    93: ('Σ*⁺ → Λπ, Σπ', 'line, family, record'),
    94: ('Σ*⁰ → Λπ, Σπ', 'line, family, record'),
    95: ('Σ*⁻ → Λπ, Σπ', 'line, family, record'),
    96: ('Ξ*⁰ → Ξπ', 'line, family, record'),
    97: ('Ξ*⁻ → Ξπ', 'line, family, record'),
    98: ('Σc⁺⁺ → Λcπ⁺', 'line, record'),
    99: ('Σc⁺ → Λcπ⁰', 'line, record'),
    100: ('Σc⁰ → Λcπ⁻', 'line, record'),
    101: ('Σc*⁺⁺ → Λcπ⁺', 'line, record'),
    102: ('Σc*⁺ → Λcπ⁰', 'line, record'),
    103: ('Σc*⁰ → Λcπ⁻', 'line, record'),
    104: ('Ξc*⁺ → Ξcπ', 'line, record'),
    105: ('Ξc*⁰ → Ξcπ', 'line, record'),
    106: ('Σb⁺ → Λbπ⁺', 'line, record'),
    107: ('Σb⁻ → Λbπ⁻', 'line, record'),
    108: ('Σb*⁺ → Λbπ⁺', 'line, record'),
    109: ('Σb*⁻ → Λbπ⁻', 'line, record'),
    110: ('Ξb(5945)⁰ → Ξbπ', 'line, record'),
    111: ('Ξb(5955)⁻ → Ξbπ', 'line, record'),
    112: ('Σ*⁺ → Λπ', 'line, family, record'),
    113: ('Σ*⁺ → Σπ', 'line, family, record'),
    114: ('ρ⁰ → π⁺π⁻', 'line, current, pole'),
    115: ('ρ± → π±π⁰', 'line, current, pole'),
    116: ('K*⁰ → Kπ', 'line, site'),
    117: ('K*± → Kπ', 'line, site'),
    118: ('φ → K K̄', 'line, site'),
    119: ('D*⁺ → Dπ', 'line, site, pole'),
    120: ('K*± → Kπ (second record)', 'line, site'),
    121: ('ω → π⁺π⁻π⁰', 'line, current, through'),
    122: ('ω → π⁰γ', 'site, current'),
    123: ('π⁰ → γγ', 'loop'),
    124: ('η → γγ', 'site, loop'),
    125: ('η′ → γγ', 'site, loop'),
    126: ('J/ψ → e⁺e⁻', 'site, meet, pole'),
    127: ('Υ(1S) → e⁺e⁻', 'site, meet, pole'),
    128: ('ηc → γγ', 'site, meet, pole'),
    129: ('J/ψ total', 'site, meet, pole'),
    130: ('Υ(1S) total', 'site, meet, pole'),
    131: ('ηc total', 'site, meet, pole'),
    132: ('ηb(1S) total', 'site, meet, pole'),
}

# Printed model column of the old register. Used only in reporting and checks.
REGISTER_REFERENCE = {
    92: ('114.0504421399', 'MeV'),
    93: ('36.06093138908', 'MeV'),
    94: ('37.66941476497', 'MeV'),
    95: ('38.07909107956', 'MeV'),
    96: ('9.530824860991', 'MeV'),
    97: ('10.65466447383', 'MeV'),
    98: ('1.851361524173', 'MeV'),
    99: ('2.274607773518', 'MeV'),
    100: ('1.836380963859', 'MeV'),
    101: ('14.27070271131', 'MeV'),
    102: ('15.07872813179', 'MeV'),
    103: ('14.2898645495', 'MeV'),
    104: ('2.094231601111', 'MeV'),
    105: ('2.096568270513', 'MeV'),
    106: ('5.85047976842', 'MeV'),
    107: ('5.842787069476', 'MeV'),
    108: ('9.985779043926', 'MeV'),
    109: ('9.990789384939', 'MeV'),
    110: ('0.836794210985', 'MeV'),
    111: ('0.8372725683573', 'MeV'),
    112: ('31.18390757403', 'MeV'),
    113: ('4.877023815049', 'MeV'),
    114: ('147.6109683677', 'MeV'),
    115: ('148.7425995258', 'MeV'),
    116: ('47.09776948435', 'MeV'),
    117: ('45.47370541545', 'MeV'),
    118: ('3.531729679171', 'MeV'),
    119: ('0.08322386944258', 'MeV'),
    120: ('45.47370541545', 'MeV'),
    121: ('7.827313982496', 'MeV'),
    122: ('0.7000213989984', 'MeV'),
    123: ('7.795725785524', 'eV'),
    124: ('0.5169534682474', 'keV'),
    125: ('4.333344485232', 'keV'),
    126: ('5.366405159286', 'keV'),
    127: ('1.341601289822', 'keV'),
    128: ('4.87508186242', 'keV'),
    129: ('93.92088351288', 'keV'),
    130: ('54.0626356858', 'keV'),
    131: ('30.13177040851', 'MeV'),
    132: ('9.672115120385', 'MeV'),
}


# MeV per elementary step in the old printed table. Its M equalled this
# display calibration times the historical sixth-order count. Used only to
# check the old model column after computing every dimensionless answer.
REFERENCE_MEV_PER_BASE_STEP = 0.51099895069
REFERENCE_MEV_PER_UNIT = {"MeV": 1., "keV": 1e-3, "eV": 1e-6}


PRESCRIPTION_MEANINGS = {
    "line": "normalized L=1 two-product release with its emitter, clock and terminal",
    "family": "parent or daughter family with a specified log trace",
    "record": "specified end order and spin or receiver record",
    "site": "specified location of the normalized source and its recipient",
    "current": "oriented end currents and their transverse polarizations",
    "pole": "choice of parent pole or real-axis coordinate and continued momentum",
    "through": "coherent intermediate vector channels and three-body measure",
    "loop": "two-photon loop normalization",
    "meet": "prescribed L=J+1 colour receiver and charged-pair thresholds",
}


def resolved_products(row):
    """Charge-resolved final records included in each archived channel."""
    if row in BARYON_ROWS:
        _, _, products = BARYON_ROWS[row]
        labels = {
            ("uud","a"):"p", ("udd","a"):"n", ("uds","o"):"Λ",
            ("uus","a"):"Σ⁺", ("uds","a"):"Σ⁰", ("dds","a"):"Σ⁻",
            ("uss","a"):"Ξ⁰", ("dss","a"):"Ξ⁻", ("udc","o"):"Λc⁺",
            ("udb","o"):"Λb⁰", ("usc","o"):"Ξc⁺", ("dsc","o"):"Ξc⁰",
            ("usb","o"):"Ξb⁰", ("dsb","o"):"Ξb⁻",
        }
        pions = {"p0": "π⁰", "p+": "π⁺", "p+~": "π⁻"}
        return " | ".join(labels[w,rec]+" "+pions[e] for w,rec,e in products)
    pairs = {
        114: "π⁺ π⁻", 115: "π± π⁰", 116: "K⁰ π⁰ | K⁺ π⁻",
        117: "K⁺ π⁰ | K⁰ π⁺ (and charge conjugates)",
        118: "K⁰ anti-K⁰ | K⁺ K⁻", 119: "D⁺ π⁰ | D⁰ π⁺",
        121: "π⁺ π⁻ π⁰ (three intermediate ρ amplitudes summed)",
        122: "π⁰ γ", 123: "γ γ", 124: "γ γ", 125: "γ γ", 126: "e⁺ e⁻",
        127: "e⁺ e⁻", 128: "γ γ",
        129: "prescribed L=2 colour receiver | charged lepton and end pairs",
        130: "prescribed L=2 colour receiver | charged lepton and end pairs",
        131: "prescribed L=1 colour receiver | γ γ",
        132: "prescribed L=1 colour receiver | γ γ",
    }
    return pairs[117 if row==120 else row]


def reading(row):
    if row >= 129:
        return "total", "full pole of the registered channels"
    if row == 119:
        return "partial", "pole of the selected two Dπ channels"
    if row in (126,127,128):
        return "partial", "selected channel evaluated at the real part of the full pole"
    if row == 121:
        return "partial", "coherent three-body rate on the parent mass shell"
    if row in (114,115):
        return "partial", "real-axis rate at the parent Breit–Wigner mass"
    if 123 <= row <= 125:
        return "partial", "two-photon rate on the parent mass shell"
    return "partial", "real-axis rate into the listed products"


def previous_use(row):
    """Specific prior access to comparison data, where the source documents it."""
    notes = []
    if row == 96:
        notes.append("The older odd-seat face prescription was first associated with this comparison (OP11 §4); CXJ5 uses its listed baryon emission.")
    if 98 <= row <= 111:
        notes.append("Historical heavy-parent mass term selected using mass rows (R282 §83.2).")
    if 116 <= row <= 120:
        notes.append("Vector face-clock rule first considered with the comparison rows in view (OP11 §§2,7).")
    if row == 118:
        notes.append("Two-line clock composition retained from alternatives; this row identified it (OP11 §2).")
    if row == 119:
        notes.append("Terminal density first found with the D*⁺ width in view (OP11 §5).")
    if row in (126,127,129,130):
        notes.append("Electromagnetic annihilation normalization first identified with G126 and G127 in view (OP11 §3).")
    if 128 <= row <= 132:
        notes.append("Two released-record energy normalization first considered with these rows in view (OP11 §§1,7).")
    return " ".join(notes) or "Inherited prescriptions; no row-specific data use identified here."


def write_table(destination):
    results = compute()
    if not np.isclose(results[93], results[112] + results[113], rtol=3e-14, atol=0.):
        raise ValueError("the charge-resolved Σ*⁺ channels do not sum")
    if results[117] != results[120]:
        raise ValueError("the duplicate K* comparison records differ")
    rows = []
    for n, value in sorted(results.items()):
        name, prescriptions = ROW_LABELS[n]
        scope, coordinate = reading(n)
        target_text, target_unit = REGISTER_REFERENCE[n]
        reference_energy = REFERENCE_MEV_PER_BASE_STEP * Rp
        reference = float(target_text)*REFERENCE_MEV_PER_UNIT[target_unit]/reference_energy
        width = float(value)/system
        relative_difference = (width-reference)/reference
        if not np.isfinite(width) or width <= 0 or abs(relative_difference) > 3e-9:
            raise ValueError(f"G{n:03d} published model value mismatch: {relative_difference:.3g}")
        overlap = {
            93: "G093 = G112 + G113", 112: "included in G093", 113: "included in G093",
            117: "same calculation as G120", 120: "second comparison label for G117",
            126: "selected from G129", 127: "selected from G130", 128: "selected from G131",
        }.get(n, "")
        rows.append({"register_id": f"G{n:03d}", "channel": name,
                     "final_records": resolved_products(n), "scope": scope,
                     "width_coordinate": coordinate, "gamma_over_M": format(width,".15g"),
                     "historical_model_width": target_text, "historical_unit": target_unit,
                     "historical_model_gamma_over_M": format(reference,".15g"),
                     "relative_difference": format(relative_difference,".6g"),
                     "archived_prescriptions": " | ".join(
                         PRESCRIPTION_MEANINGS[key] for key in prescriptions.split(", ")),
                     "prior_use_of_data": previous_use(n),
                     "overlap_with_other_rows": overlap})
    with destination.open("w", newline="", encoding="utf-8-sig") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    maximum = max(abs(float(row["relative_difference"])) for row in rows)
    print(f"{len(rows)} registered widths; 37 partial, 4 registered full poles; "
          f"maximum relative difference from the historical model column {maximum:.3g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path,
                        default=Path(__file__).with_name("registered_widths.csv"))
    write_table(parser.parse_args().out)
