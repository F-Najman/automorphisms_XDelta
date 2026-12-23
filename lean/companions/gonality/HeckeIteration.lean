import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-! Twisted iteration and the finite-orbit cusp argument in Lemma 5.1 (`lem:iterate`, revision
`395e542`) and Lemma 5.3 (`lem:cusps`). -/

namespace Paper60.GonalityBridge

open TauCeti.AlgebraicGeometry
open Function

noncomputable section

variable {X : Type*}

/-- Conjugate a permutation successively by the given Galois permutation of points. -/
def conjugateIterate (σ u : Equiv.Perm X) : ℕ → Equiv.Perm X
  | 0 => u
  | n + 1 => (σ.symm.trans (conjugateIterate σ u n)).trans σ

/-- An additive map on divisors is determined by its values on point divisors. -/
private theorem hom_eq_of_point {A B : WeilDivisor X →+ WeilDivisor X}
    (h : ∀ x, A (WeilDivisor.ofPoint x) = B (WeilDivisor.ofPoint x)) : A = B := by
  apply AddMonoidHom.ext
  intro D
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, hD, hE]
  | single x n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, h]

private theorem pushforward_conjugate_succ (σ u : Equiv.Perm X) (n : ℕ) (D : WeilDivisor X) :
    WeilDivisor.pushforward (conjugateIterate σ u (n + 1)) (WeilDivisor.pushforward σ D) =
      WeilDivisor.pushforward σ (WeilDivisor.pushforward (conjugateIterate σ u n) D) := by
  have h : (conjugateIterate σ u (n + 1)) ∘ σ = σ ∘ (conjugateIterate σ u n) := by
    funext x
    simp [conjugateIterate]
  calc
    _ = WeilDivisor.pushforward ((conjugateIterate σ u (n + 1)) ∘ σ) D := by
      rw [WeilDivisor.pushforward_comp]
      rfl
    _ = WeilDivisor.pushforward (σ ∘ (conjugateIterate σ u n)) D := by rw [h]
    _ = _ := by rw [WeilDivisor.pushforward_comp]; rfl

/-- The level-one correspondence identity propagates to all Galois conjugates because
the correspondence itself is equivariant. -/
theorem conjugate_correspondence_identity (T : WeilDivisor X →+ WeilDivisor X)
    (σ u : Equiv.Perm X)
    (hσ : ∀ P, T (WeilDivisor.ofPoint (σ P)) = WeilDivisor.pushforward σ (T (WeilDivisor.ofPoint P)))
    (hu : ∀ P, T (WeilDivisor.ofPoint (u P)) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (T (WeilDivisor.ofPoint P))) :
    ∀ n P, T (WeilDivisor.ofPoint (conjugateIterate σ u n P)) =
      WeilDivisor.pushforward (conjugateIterate σ u (n + 1)) (T (WeilDivisor.ofPoint P)) := by
  intro n
  induction n with
  | zero => exact hu
  | succ n ih =>
    intro P
    obtain ⟨Q, rfl⟩ := σ.surjective P
    have hc : conjugateIterate σ u (n + 1) (σ Q) = σ (conjugateIterate σ u n Q) := by
      simp [conjugateIterate]
    rw [hc, hσ, ih, hσ, pushforward_conjugate_succ]

/-- Lemma 5.1 of revision `395e542` (`lem:iterate`) as an equality on arbitrary divisors, proved
from the equivariance and correspondence identity on point divisors. -/
theorem iterate_correspondence_identity (T : WeilDivisor X →+ WeilDivisor X)
    (σ u : Equiv.Perm X)
    (hσ : ∀ P, T (WeilDivisor.ofPoint (σ P)) = WeilDivisor.pushforward σ (T (WeilDivisor.ofPoint P)))
    (hu : ∀ P, T (WeilDivisor.ofPoint (u P)) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (T (WeilDivisor.ofPoint P))) :
    ∀ n D, (T^[n]) (WeilDivisor.pushforward u D) =
      WeilDivisor.pushforward (conjugateIterate σ u n) ((T^[n]) D) := by
  have hstep (n : ℕ) (D : WeilDivisor X) :
      T (WeilDivisor.pushforward (conjugateIterate σ u n) D) =
        WeilDivisor.pushforward (conjugateIterate σ u (n + 1)) (T D) := by
    have h : T.comp (WeilDivisor.pushforward (conjugateIterate σ u n)) =
        (WeilDivisor.pushforward (conjugateIterate σ u (n + 1))).comp T :=
      hom_eq_of_point fun P => by
        simpa only [AddMonoidHom.comp_apply, WeilDivisor.pushforward_ofPoint] using
          conjugate_correspondence_identity T σ u hσ hu n P
    exact DFunLike.congr_fun h D
  intro n D
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]

/-- If a locus contains the support of the image of each of its point divisors, it contains
the support after application to any divisor supported there. -/
theorem support_subset_of_forwardClosed (T : WeilDivisor X →+ WeilDivisor X) (S : Set X)
    (hclosed : ∀ P ∈ S, (↑(T (WeilDivisor.ofPoint P)).support : Set X) ⊆ S)
    {D : WeilDivisor X} (hD : (↑D.support : Set X) ⊆ S) :
    (↑(T D).support : Set X) ⊆ S := by
  let V := (Finsupp.supported ℤ ℤ S).toAddSubgroup
  have hmem : ∀ P ∈ S, WeilDivisor.ofPoint P ∈ V.comap T := by
    intro P hP
    exact (Finsupp.mem_supported (R := ℤ) _).mpr (hclosed P hP)
  have incl : AddSubgroup.closure (WeilDivisor.ofPoint '' S) ≤ V.comap T := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨P, hP, rfl⟩
    exact hmem P hP
  exact (Finsupp.mem_supported (R := ℤ) _).mp
    (incl (WeilDivisor.mem_closure_ofPoint_image_of_support_subset hD))

/-- The union of the supports of all iterates of the point divisor at `P`. -/
def forwardDivisorOrbit (T : WeilDivisor X →+ WeilDivisor X) (P : X) : Set X :=
  ⋃ n : ℕ, (↑((T^[n]) (WeilDivisor.ofPoint P)).support : Set X)

/-- Under a twisted correspondence identity, a point in a forward-closed locus has its image's
entire forward orbit in the union of the images of the locus by the conjugates. -/
theorem forwardDivisorOrbit_image_subset (T : WeilDivisor X →+ WeilDivisor X)
    (σ u : Equiv.Perm X)
    (hσ : ∀ P, T (WeilDivisor.ofPoint (σ P)) = WeilDivisor.pushforward σ (T (WeilDivisor.ofPoint P)))
    (hu : ∀ P, T (WeilDivisor.ofPoint (u P)) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (T (WeilDivisor.ofPoint P)))
    (S : Set X) (hclosed : ∀ P ∈ S, (↑(T (WeilDivisor.ofPoint P)).support : Set X) ⊆ S)
    {P : X} (hP : P ∈ S) :
    forwardDivisorOrbit T (u P) ⊆ ⋃ w ∈ Set.range (conjugateIterate σ u), w '' S := by
  classical
  have hiter (n : ℕ) : (↑((T^[n]) (WeilDivisor.ofPoint P)).support : Set X) ⊆ S := by
    induction n with
    | zero => simpa [WeilDivisor.support_ofPoint] using hP
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact support_subset_of_forwardClosed T S hclosed ih
  intro R hR
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hR
  rw [← WeilDivisor.pushforward_ofPoint u,
    iterate_correspondence_identity T σ u hσ hu] at hn
  change R ∈ (((T^[n]) (WeilDivisor.ofPoint P)).mapDomain
    (conjugateIterate σ u n)).support at hn
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hn)
  exact Set.mem_iUnion₂.mpr ⟨conjugateIterate σ u n, ⟨n, rfl⟩, Q, hiter n hQ, rfl⟩

/-- The forward orbit of the image of a point in a finite forward-closed locus is finite
if the conjugates of the automorphism form a finite set. -/
theorem finite_forwardDivisorOrbit_image (T : WeilDivisor X →+ WeilDivisor X)
    (σ u : Equiv.Perm X)
    (hσ : ∀ P, T (WeilDivisor.ofPoint (σ P)) = WeilDivisor.pushforward σ (T (WeilDivisor.ofPoint P)))
    (hu : ∀ P, T (WeilDivisor.ofPoint (u P)) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (T (WeilDivisor.ofPoint P)))
    (hconj : (Set.range (conjugateIterate σ u)).Finite)
    {S : Set X} (hS : S.Finite)
    (hclosed : ∀ P ∈ S, (↑(T (WeilDivisor.ofPoint P)).support : Set X) ⊆ S)
    {P : X} (hP : P ∈ S) : (forwardDivisorOrbit T (u P)).Finite :=
  (hconj.biUnion fun w _ => hS.image w).subset
    (forwardDivisorOrbit_image_subset T σ u hσ hu S hclosed hP)

/-- Lemma 5.3 for a finite forward-closed locus and an infinite forward orbit at each point
outside it, assuming finitely many Galois conjugates of the automorphism. -/
theorem mapsTo_of_infinite_forwardDivisorOrbit (T : WeilDivisor X →+ WeilDivisor X)
    (σ u : Equiv.Perm X)
    (hσ : ∀ P, T (WeilDivisor.ofPoint (σ P)) = WeilDivisor.pushforward σ (T (WeilDivisor.ofPoint P)))
    (hu : ∀ P, T (WeilDivisor.ofPoint (u P)) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (T (WeilDivisor.ofPoint P)))
    (hconj : (Set.range (conjugateIterate σ u)).Finite)
    {S : Set X} (hS : S.Finite)
    (hclosed : ∀ P ∈ S, (↑(T (WeilDivisor.ofPoint P)).support : Set X) ⊆ S)
    (hinfinite : ∀ P ∉ S, (forwardDivisorOrbit T P).Infinite) :
    Set.MapsTo u S S := by
  intro P hP
  by_contra hn
  exact (hinfinite (u P) hn) (finite_forwardDivisorOrbit_image T σ u hσ hu hconj hS hclosed hP)

#print axioms conjugate_correspondence_identity
#print axioms iterate_correspondence_identity
#print axioms forwardDivisorOrbit_image_subset
#print axioms finite_forwardDivisorOrbit_image
#print axioms mapsTo_of_infinite_forwardDivisorOrbit

end

end Paper60.GonalityBridge
