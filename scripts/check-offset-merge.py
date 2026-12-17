"""独立逐步复算错步汇合；不使用 Lean 的整除判据。"""
if not __debug__:
    raise RuntimeError("请保留断言")


def walk(x, n):
    row = [x]
    for _ in range(n):
        m = row[-1]
        row.append(3*m+1 if m%2 else m//2)
    return row


def check_overlap(t):
    x, y = 16*t+11, 32*t+23
    a, b = walk(x, 6), walk(y, 7)
    hits = [(i,j) for i,u in enumerate(a) for j,v in enumerate(b) if u == v]
    assert hits == [(6,7)], (t,hits)
    assert a[6] == b[7] == 54*t+40
    return a[6]


def check(t, at=None):
    x,y=16*t+11,32*t+23
    a,b=walk(x, at or 8),walk(y,8)
    assert check_overlap(t)==a[6]==b[7]
    assert a[7]==b[8]==27*t+20
    assert min(a[:8])==x and min(b[:8])==y>b[8]
    if at is not None:assert min(a[:at])==x>a[at]
    return a,b


def construct(n,bound):
    D,A=3**(n+4),48*2**n
    L=1
    while A*2**L<=D:L+=1
    assert D<A*2**L<=2*D
    mod=2**(n+2+L)
    r0=pow(3**(n+1),-1,2**L)
    q=((2**(n+2)*r0-1)*pow(27,-1,mod))%mod
    r=(27*q+1)//2**(n+2)
    k=max(0,(27*bound+1+39*2**L-r)//(27*2**L)+1)
    x=12*(q+k*mod)-1
    assert x>bound and x%32==27
    time=7+2*n+L
    a,b=check(x//16,time)
    assert time-8>=n and a[7]==b[8]
    return x,time


for t in range(513):
    check_overlap(t)
for i in range(2048):
    a,_=check(i)
    assert (a[8]<a[0])==(i%2==0)
assert check(1,96)[0][7]==47
assert check(0,8)[0][8]==10
assert check(3,11)[0][7]==101
cases=0
for n in [*range(1,65),100,250,500]:
    for bound in (0,10**50):
        construct(n,bound);cases+=1
assert cases==134
print("513 full-prefix pairs; 2048 first-drop checks; 134 large constructions")
