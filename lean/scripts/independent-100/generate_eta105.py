from itertools import product
from math import gcd
from pathlib import Path
import numpy as np
from sympy import Matrix
import json
D=[1,3,5,7,15,21,35,105]
V=np.array([[105*gcd(c,d)**2//(c*d) for d in D] for c in D])
E=np.array(list(product(range(-3,4),repeat=7))); E=np.column_stack([E,4-E.sum(axis=1)])
orders=E@V.T
mask=((orders%24==0)&(orders>=24)).all(axis=1)
for p in (3,5,7): mask &= E[:,[i for i,d in enumerate(D) if d%p==0]].sum(axis=1)%2==0
def Laurent(e,n):
 h=sum(i*j for i,j in zip(e,D))//24
 b=[1]+[0]*(n-h)
 for d,v in zip(D,e):
  for k in range(d,n-h+1,d):
   for _ in range(abs(v)):
    if v>0:
     for i in range(n-h,k-1,-1):b[i]-=b[i-k]
    else:
     for i in range(k,n-h+1):b[i]+=b[i-k]
 return [b[i-h] if i>=h else 0 for i in range(-12,n+1)]
mask=(orders%24==0).all(axis=1)&(orders[:,:-1]>=24).all(axis=1)&(orders[:,-1]>=-12*24)
for p in (3,5,7): mask &= E[:,[i for i,d in enumerate(D) if d%p==0]].sum(axis=1)%2==0
es=sorted(E[mask].tolist(),key=lambda x:(max(0,-sum(i*j for i,j in zip(x,D))//24),sum(map(abs,x))))
rows=[];terms=[];pivs=[]
for e in es:
 row=Matrix([Laurent(e,32)]); expr={tuple(e):1}
 for v,b,pe in zip(rows,terms,pivs):
  c=row[pe]
  if c:
   row-=c*v
   for k,q in b.items():expr[k]=expr.get(k,0)-c*q
 if not any(row):continue
 pe=next(i for i,v in enumerate(row) if v);c=row[pe];rows.append(row/c);terms.append({k:q/c for k,q in expr.items() if q});pivs.append(pe)
 if sum(i>=13 for i in pivs)==13:break
forms=[v for v,k in zip(terms,pivs) if k>=13]
print('rank',len(forms),flush=True)
B=Matrix.vstack(*[v[:,13:] for v,k in zip(rows,pivs) if k>=13]);ps=list(B.rref()[1]);act=[]
for form in forms:
 a=sum((Matrix([Laurent(k,352)])*v for k,v in form.items()),Matrix.zeros(1,365))
 act.append([a[12+11*i]+(11*a[12+i//11] if i%11==0 else 0) for i in range(1,33)])
M=Matrix(act)[:,ps]*B[:,ps].inv()
print('stable',M*B==Matrix(act),'trace',(M*M).trace())
assert M*B==Matrix(act) and (M*M).trace()==148
dest=Path(__file__).with_name('eta105.json')
dest.write_text(json.dumps(dict(divisors=D,forms=[[dict(exponents=k,scalar=str(v)) for k,v in form.items()] for form in forms],pivot_q_indices=[1+i for i in ps],T_row_matrix=[[str(x) for x in M.row(i)] for i in range(len(forms))],sturm_bound=32,trace_square=148),indent=2)+'\n')
