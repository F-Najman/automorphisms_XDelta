"""Reproduce the numeric C06 witness in Sage's row-vector convention."""
import json
from sage.all import ModularSymbols

ambient = ModularSymbols(105, 2, sign=1)
cusps = ambient.cuspidal_subspace()
basis = cusps.basis_matrix()
action = ambient.hecke_matrix(11)
restriction = cusps.hecke_matrix(11)
assert basis * action == restriction * basis
assert (restriction * restriction).trace() == 148
assert cusps.hecke_matrix(121).trace() == 5

def rows(matrix):
    assert matrix.denominator() == 1
    return [[int(value) for value in row] for row in matrix.rows()]

print(json.dumps({
    "level": 105, "weight": 2, "sign": 1, "prime": 11,
    "ambient_manin_basis": [[int(x) for x in s.tuple()] for s in ambient.manin_symbols_basis()],
    "cuspidal_basis_in_ambient": rows(basis), "ambient_T11": rows(action),
    "cuspidal_T11": rows(restriction), "trace_T11_squared": 148, "trace_T121": 5
}, indent=2))
