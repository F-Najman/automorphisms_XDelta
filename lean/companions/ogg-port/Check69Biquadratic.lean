import Mathlib

/-! # A four-dimensional extension with two independent square roots is biquadratic -/

namespace Paper60.OpusBases.X69.Biquadratic
open scoped IntermediateField
noncomputable section

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero F]
  [FiniteDimensional F L]

private theorem unique_nonidentity {T : Type*} [Group T] [Finite T]
    (h : Nat.card T ≤ 2) {s u : T} (hs : s ≠ 1) (hu : u ≠ 1) : s = u := by
  classical
  let := Fintype.ofFinite T
  by_contra hsu
  have hc := Finset.card_le_univ ({s,u,1} : Finset T)
  rw [Nat.card_eq_fintype_card] at h
  simp [hs, hu, hsu] at hc
  omega

omit [CharZero F] in
private theorem moved {E : IntermediateField F L} [IsGalois F E]
    {x : L} (he : x ∈ E) (ho : x ∉ Set.range (algebraMap F L)) :
    ∃ σ : E ≃ₐ[F] E, σ (⟨x,he⟩ : E) ≠ ⟨x,he⟩ := by
  by_contra! h
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (⟨x,he⟩ : E)).mpr h
  exact ho ⟨r, congrArg Subtype.val hr⟩

omit [CharZero F] [FiniteDimensional F L] in
private theorem neg_of_moved {E : IntermediateField F L} {x : L}
    (he : x ∈ E) (hk : x^2 ∈ Set.range (algebraMap F L)) {σ : E ≃ₐ[F] E}
    (hm : σ (⟨x,he⟩ : E) ≠ ⟨x,he⟩) :
    σ (⟨x,he⟩ : E) = -⟨x,he⟩ := by
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp _).resolve_left hm
  rw [← map_pow]
  obtain ⟨r,hr⟩ := hk
  have h : (⟨x,he⟩ : E)^2 = algebraMap F E r := by
    apply Subtype.ext
    exact hr.symm
  rw [h, σ.commutes]

/-- A degree bound and three nontrivial square classes force the full
biquadratic extension. -/
theorem full {v z : L}
    (deg_v : Module.finrank F F⟮v⟯ = 2) (deg_z : Module.finrank F F⟮z⟯ = 2)
    (degree_le_four : Module.finrank F L ≤ 4)
    (v_out : v ∉ Set.range (algebraMap F L))
    (z_out : z ∉ Set.range (algebraMap F L))
    (vz_out : v*z ∉ Set.range (algebraMap F L))
    (v_sq_mem : v^2 ∈ Set.range (algebraMap F L))
    (z_sq_mem : z^2 ∈ Set.range (algebraMap F L)) :
    F⟮v⟯ ⊔ F⟮z⟯ = ⊤ ∧ Module.finrank F L = 4 ∧ IsGalois F L := by
  let Q : IntermediateField F L := F⟮v⟯ ⊔ F⟮z⟯
  let : Algebra.IsQuadraticExtension F F⟮v⟯ := ⟨deg_v⟩
  let : Algebra.IsQuadraticExtension F F⟮z⟯ := ⟨deg_z⟩
  have hn : Normal F Q := IntermediateField.normal_sup _ _ _ _
  let : IsGalois F Q := isGalois_iff.mpr ⟨inferInstance, hn⟩
  have four_le_Q : 4 ≤ Module.finrank F Q := by
    have hd := IntermediateField.finrank_dvd_of_le_right (show F⟮v⟯ ≤ Q from le_sup_left)
    rw [deg_v] at hd
    by_contra! hh
    have hc : Nat.card (Q ≃ₐ[F] Q) ≤ 2 := by rw [IsGalois.card_aut_eq_finrank]; omega
    have hv : v ∈ Q := le_sup_left (a := F⟮v⟯) (b := F⟮z⟯)
      (IntermediateField.mem_adjoin_simple_self _ _)
    have hz : z ∈ Q := le_sup_right (a := F⟮v⟯) (b := F⟮z⟯)
      (IntermediateField.mem_adjoin_simple_self _ _)
    obtain ⟨s,hs⟩ := moved hv v_out
    obtain ⟨u,hu⟩ := moved hz z_out
    obtain ⟨r,hr⟩ := moved (Q.mul_mem hv hz) vz_out
    have sn : s ≠ 1 := fun e => hs (by rw [e]; rfl)
    have un : u ≠ 1 := fun e => hu (by rw [e]; rfl)
    have rn : r ≠ 1 := fun e => hr (by rw [e]; rfl)
    rw [unique_nonidentity hc un sn] at hu
    rw [unique_nonidentity hc rn sn] at hr
    apply hr
    change s ((⟨v,hv⟩ : Q) * ⟨z,hz⟩) = (⟨v,hv⟩ : Q) * ⟨z,hz⟩
    rw [map_mul, neg_of_moved hv v_sq_mem hs, neg_of_moved hz z_sq_mem hu, neg_mul_neg]

  have htop : Q = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top']
    exact degree_le_four.trans four_le_Q
  refine ⟨htop, le_antisymm degree_le_four ?_, isGalois_iff_isGalois_top.mp ?_⟩
  · rwa [htop, IntermediateField.finrank_top'] at four_le_Q
  · rw [← htop]
    infer_instance

end
end Paper60.OpusBases.X69.Biquadratic
#print axioms Paper60.OpusBases.X69.Biquadratic.full
