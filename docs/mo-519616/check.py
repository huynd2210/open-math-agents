"""Cross-check the definition and the explicit odd abundant example.

Run with Python 3 and curl. No external Python dependencies.
"""
from subprocess import check_output
from math import isqrt
def divisors(n):
    low=[d for d in range(1,isqrt(n)+1) if n%d==0]
    return sorted(set(low+[n//d for d in low]))
def good(n):
    ds=divisors(n)
    # Work with the complement among the proper divisors.
    k=sum(ds)-2*n+1
    if k<0:return False
    bits=1
    for d in ds[:-1]:
        if d>k: break
        bits |= bits<<d
    return bool((bits>>k)&1)
data = check_output(['curl', '-fsSL', '--max-time', '30',
                     'https://oeis.org/A125225/b125225.txt'], text=True)
ref = [int(line.split()[1]) for line in data.splitlines()
       if line and line[0].isdigit()][:1000]
assert len(ref)==1000 and [n for n in range(1,ref[-1]+1) if good(n)]==ref
print('1000 terms match through',ref[-1])
m=945*1931
assert m%2 and sum(divisors(m))>2*m and not good(m)
print('direct subset-sum check of',m,'passed')

