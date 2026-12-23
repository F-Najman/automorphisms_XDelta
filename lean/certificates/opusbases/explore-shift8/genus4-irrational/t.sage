S = CuspForms(Gamma0(38),2)
print([m for m in dir(S) if 'atkin' in m.lower()])
M = ModularSymbols(Gamma0(38),2,sign=1).cuspidal_subspace()
print([m for m in dir(M) if 'atkin' in m.lower()])
