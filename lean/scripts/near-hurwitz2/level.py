OUT='/home/fnajman/automorphisms_XDelta_x20/lean/Paper60/NearHurwitzWork/'
# tag,row,N,deltastr,g,M,ks, nil (n,K,D,memD,triple) or None, modsig, coneexpl
rows=[
 ('32',10,32,'⟨-1, 17⟩',5,32,[1,2,3,5,6],(128,8,'Dv128','mem_Dv128','triple_128_8'),'(0; 2, 2, 2, 4)','Γ₀(8)⁺'),
 ('28',6,28,'⟨-1, 13, 15⟩',4,36,[1,2,3,4,7],None,'(0; 2, 2, 2, 3)','Γ₀(7)⁺'),
 ('40a',16,40,'⟨-1, 21⟩',9,64,[1,2,3,5,6],(256,16,'Dv256','mem_Dv256','triple_256_16'),'(0; 2, 2, 2, 4)','Γ₀(10)⁺'),
 ('40b',17,40,'⟨-1, 9, 21, 31⟩',5,32,[1,2,3,5,6],(128,8,'Dv128','mem_Dv128','triple_128_8'),'(0; 2, 2, 2, 4)','Γ₀(10)⁺'),
 ('45',20,45,'⟨-1, 34⟩',5,48,[1,2,3,4,7],None,'(0; 2, 2, 2, 3)','Γ₀(5)⁺'),
 ('54',27,54,'⟨-1, 35⟩',10,108,[1,2,3,4,7],None,'(0; 2, 2, 2, 3)','Γ₀(6)⁺'),
 ('96',37,96,'⟨-1, 43⟩',17,128,[1,2,3,5,6],(512,32,'D512','mem_D512','triple_512_32'),'(0; 2, 2, 2, 4)','Γ₀(6)⁺'),
]
ell={
 '32':'cone points: two of order `2` from the elliptic points of `Γ₀(8)⁺`, and the `24` cusps, in two\norbits with ramification `2` (`16` cusps) and `4` (`8` cusps)',
 '28':'cone points: two of order `2` and one of order `3` from the elliptic points of `Γ₀(7)⁺`, and the\n`18` cusps, with ramification `2`',
 '40a':'cone points: two of order `2` and one of order `4` from the elliptic points of `Γ₀(10)⁺`, and\nthe `32` cusps, with ramification `2`',
 '40b':'cone points: two of order `2` and one of order `4` from the elliptic points of `Γ₀(10)⁺`, and\nthe `16` cusps, with ramification `2`',
 '45':'cone points: three of order `2` from the elliptic points of `Γ₀(5)⁺`, and the `16` cusps, with\nramification `3`',
 '54':'cone points: three of order `2` from the elliptic points of `Γ₀(6)⁺`, and the `36` cusps, with\nramification `3`',
 '96':'cone points: three of order `2` from the elliptic points of `Γ₀(6)⁺`, and the `32` cusps, with\nramification `4`',
}
for tag,row,N,ds,g,M,ks,nil,sig,nor in rows:
    K=2*g-2
    S=', '.join(str(k*M) for k in ks)
    imports=f"import Paper60.NearHurwitzWork.L{tag}Genus\nimport Paper60.NearHurwitzWork.Exclude\n"
    if nil: imports+="import Paper60.NearHurwitzWork.GapChecks2\n"
    imports+="import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound\n"
    if nil:
        n0=nil[0]
        excl=f"""* **Riemann–Hurwitz** for `X → X/Aut` with `K = 2g - 2 = {K}`: `n = {n0} = 4 · {M}` admits no
  branch data (`NearHurwitzWork.three_of_branch` and the check `{nil[4]}`).
"""
        skipk="2, 3, 5, 6"
        sigs="`k = 2`: `(2, 4, 8)`; `k = 3`: `(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 5`: `(2, 4, 5)`; `k = 6`: `(2, 3, 8)`"
        why="every cone order of the modular group is `2` or `4`, and each of these signatures has an index divisible by `4`"
    else:
        excl=""
        skipk="2, 3, 4, 7"
        sigs="`k = 2`: `(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 3`: `(2, 3, 9)`; `k = 4`: `(2, 3, 8)`; `k = 7`: `(2, 3, 7)`"
        why="every cone order of the modular group is `2` or `3`, and each of these signatures contains `2` and `3`"
    hi=84*(g-1); lo=48*(g-1)
    nilthm=""
    nilhave=""
    if nil:
        n0,K0,D,memD,tri=nil
        nilthm=f"""
/-- **`X_Δ({N})` does not have `{n0}` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_{n0} : Nat.card (Analytic.Aut H) ≠ {n0} := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X{tag}) {D} {memD} {tri}
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two
"""
        nilhave=f"  have := card_aut_ne_{n0}\n"
    txt=f"""{imports}
/-! # Table 1, row {row} (zero based): `X_Δ({N})`, `Δ = {ds}`, genus `{g}`,
`{M}` modular automorphisms; partial result `#Aut ∈ {{{S}}}`

* **Genus** (`L{tag}Genus`): `g = {g}`.
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = {hi}` or `#Aut ≤ 48 (g - 1) = {lo}`.
* **Divisibility**: the `{M}` modular automorphisms (`table1_modularAutomorphisms {row}`) form a
  subgroup, so `{M} ∣ #Aut`.
{excl}
So `#Aut = k · {M}` with `k ∈ {{{', '.join(map(str,ks))}}}`.

**Why the fixed-point method of rows 36, 40, 41 does not finish this row.**  For `k ∈ {{{skipk}}}`
the order `k · {M}` exceeds `12 (g - 1)`, and the gap lemma leaves the triangle signatures
{sigs}.  The modular automorphisms are induced by the normalizer of `Γ_Δ({N})`, which is conjugate
to `{nor}` (`thm:normalizer` of the paper); the action of the modular group on `X_Δ({N})` has
signature `{sig}` ({ell[tag]}), so {why}: no fixed point of a modular automorphism can exclude
any `k`.  For `k = 2` the modular signature is moreover an index-two subsignature of one of the
candidate signatures, so finer orbifold arguments do not exclude it either. -/

namespace Paper60.NearHurwitzWork.L{tag}

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X{tag} := Analytic.Curve H

noncomputable instance : CompactSpace X{tag} :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X{tag} :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ({N})`. -/
abbrev K{tag} := MeromorphicFunction X{tag}

theorem k{tag}_genus : TauCeti.genus ℂ K{tag} = {g} :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X{tag})).trans genus_H)

instance finiteFieldAut : Finite (K{tag} ≃ₐ[ℂ] K{tag}) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k{tag}_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X{tag}) (Y := X{tag})).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K{tag} ≃ₐ[ℂ] K{tag}) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X{tag}) (Y := X{tag}))

/-- The `{M}` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {{u : Analytic.Aut H // Analytic.IsModular u}} = {M} := by
  have h := table1_modularAutomorphisms ({row} : Fin 42)
  exact h

theorem dvd_card_aut : {M} ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {{u : Analytic.Aut H // Analytic.IsModular u}} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K{tag} : ℚ) - 2 = {K} := by
  rw [k{tag}_genus]; norm_num
{nilthm}
/-- **`#Aut(X_Δ({N})) ∈ {{{S}}}`.** -/
theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({{{S}}} : Finset ℕ) := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K{tag})
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k{tag}_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k{tag}_genus] at hgap
  have hge : {M} ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
{nilhave}  obtain ⟨m, hm⟩ := dvd_card_aut
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.NearHurwitzWork.L{tag}

namespace Paper60.NearHurwitzWork

/-- **Table 1, row {row}** (partial): `X_Δ({N})` with `Δ = {ds}` has genus `{g}`, `{M}` modular
automorphisms, and `#Aut ∈ {{{S}}}`. -/
theorem table1_row{row}_genus_card_aut_mem :
    let r := NormalizerLean.Table1.entries ({row} : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = {g} ∧
      Nat.card {{u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u}} = {M} ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({{{S}}} : Finset ℕ) := by
  intro r
  exact ⟨L{tag}.genus_H, L{tag}.modular_card, L{tag}.card_aut_mem⟩

end Paper60.NearHurwitzWork
"""
    import textwrap
    a=txt.index('**Why'); b=txt.index(' -/',a)
    para=' '.join(txt[a:b].split())
    import re as _re
    para=_re.sub(r'`[^`]*`', lambda mm: mm.group(0).replace(' ','\u00a0'), para)
    para=textwrap.fill(para,width=100,break_long_words=False,break_on_hyphens=False)
    txt=txt[:a]+para.replace('\u00a0',' ')+txt[b:]
    a=txt.index('* **Hurwitz gap**')
    open(OUT+f'Level{tag}.lean','w').write(txt)
print('ok')
