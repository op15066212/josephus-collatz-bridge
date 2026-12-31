"""Recount standard odd steps on independently generated inverse branches."""
from collections import defaultdict

def step(x):
    return x//2 if x%2==0 else 3*x+1

def kids(n):
    return [(2**e*n-1)//3 for e in range(2,14)
            if (2**e*n-1)%3==0 and (2**e*n-1)%9!=0]

def check(P,a,b,L,d):
    assert 3**b<2**a and 2*3**(b*L)<=2**(a*L) and P*2**a<(P+1)*3**b
    B=10000*2**(5*b*L)*5462**d
    S=[n for n in range(1,10001) if n%2 and n%3 and (P+1)*3**b<n]
    hits=defaultdict(dict)
    for root in S:
        row=[root]
        for _ in range(d):
            row=[z for v in row for z in kids(v)]
        assert len(set(row))==4**d
        for n in row:
            t=(B//(n-1)).bit_length()-1
            k=next(i for i in range(1,L+1) if B*3**(b*i)<=2**(t+a*i)*(n-1))
            z=n
            for _ in range(b*k):
                z=kids(z)[0]
            y=z<<((B//z).bit_length()-1)
            if y<B:y*=2
            assert B<=y and P*y<=(P+1)*B
            assert k not in hits[z]
            hits[z][k]=(n,root)
            # Recount the actual odd steps, including any initial halvings.
            x=y
            while x%2==0:x=step(x)
            assert x==z
            for j in range(b*k+d+1):
                if j==b*k:assert x==n
                if j==b*k+d:assert x==root;break
                assert x%2
                x=step(x)
                while x%2==0:x=step(x)
    assert len(hits)*L>=len(S)*4**d
    if P==2 and d==0:assert hits[205]=={3:(11,11),2:(29,29),1:(77,77)}
    expected = {2: (2397, 12218, 48873), 5: (3098, 12926, 52266)}
    assert len(hits) == expected[P][d]
    print(P,d,len(S),len(hits),max(map(len,hits.values())),hits.get(205))
for p,a,b,L in [(2,2,1,3),(5,5,3,5)]:
    for d in (0,1,2):check(p,a,b,L,d)
