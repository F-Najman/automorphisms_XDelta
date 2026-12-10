import Paper60.FullScanWork.Fac69

/-! # The fundamental discriminants dividing `n`

* `fund_iff` : for `D : ℕ`, `-D` is fundamental iff `D = d` (`d ≡ 3 mod 4`), `D = 4d`
  (`d ≡ 1 mod 4`) or `D = 8d`, with `d` odd and squarefree;
* `sqf_mem` : under `FacOK n fs`, the products of the sublists of the odd primes of `fs` are
  exactly the odd squarefree divisors of `n`;
* `disc_mem` : `D ∣ n ∧ -D fundamental ↔ D ∈ discGen n fs` (the generator of the C code);
* `discCoverage` : the frozen `DiscCoverage` statement. -/

namespace Paper60.FullScanWork.Disc69

open Paper60.FullScanWork.Fac69

theorem fund_iff (D : ℕ) : Int.IsFundamentalDiscr (-(D:ℤ)) ↔
    ∃ d, Odd d ∧ Squarefree d ∧ ((D = d ∧ d % 4 = 3) ∨ (D = 4*d ∧ d % 4 = 1) ∨ D = 8*d) := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  have hneg : ∀ k : ℕ, Squarefree (-(k:ℤ)) ↔ Squarefree k := fun k => by
    rw [← Int.squarefree_natAbs]; simp
  constructor
  · rintro (⟨h4, hsq⟩ | ⟨h4, hsq, hm⟩)
    · refine ⟨D, ?_, (hneg D).mp hsq, Or.inl ⟨rfl, by omega⟩⟩
      rw [Nat.odd_iff]; omega
    · obtain ⟨k, rfl⟩ : 4 ∣ D := by omega
      have hk : (-((4*k : ℕ) : ℤ)) / 4 = -(k:ℤ) := by push_cast; omega
      rw [hk] at hsq hm
      have hsqk : Squarefree k := (hneg k).mp hsq
      rcases hm with hm | hm
      · obtain ⟨d, rfl⟩ : 2 ∣ k := by omega
        refine ⟨d, by rw [Nat.odd_iff]; omega, ?_, Or.inr (Or.inr (by ring))⟩
        exact (Nat.squarefree_mul_iff.mp hsqk).2.2
      · exact ⟨k, by rw [Nat.odd_iff]; omega, hsqk, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
  · rintro ⟨d, hodd, hsq, (⟨rfl, h3⟩ | ⟨rfl, h1⟩ | rfl)⟩
    · left; exact ⟨by omega, (hneg _).mpr hsq⟩
    · right
      have hk : (-((4*d : ℕ) : ℤ)) / 4 = -(d:ℤ) := by push_cast; omega
      rw [hk]
      exact ⟨by push_cast; omega, (hneg d).mpr hsq, by omega⟩
    · right
      have hk : (-((8*d : ℕ) : ℤ)) / 4 = -((2*d : ℕ):ℤ) := by push_cast; omega
      rw [hk]
      have hodd' := Nat.odd_iff.mp hodd
      refine ⟨by push_cast; omega, (hneg _).mpr ?_, by push_cast; omega⟩
      rw [Nat.squarefree_mul_iff]
      refine ⟨?_, Nat.prime_two.squarefree, hsq⟩
      exact Nat.coprime_two_left.mpr hodd

/-- Odd primes of the factorization. -/
def oddPrimes (fs : List (ℕ × ℕ)) : List ℕ := (fs.map Prod.fst).filter (fun p => p != 2)

/-- Odd squarefree divisors (C: the subset masks of the odd primes). -/
def sqfDivs (fs : List (ℕ × ℕ)) : List ℕ := (oddPrimes fs).sublists.map List.prod

/-- The fundamental discriminants `-D` dividing `n` (C: `cand[]`). -/
def discGen (n : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (sqfDivs fs).flatMap fun d =>
  (if d % 4 = 3 then [d] else []) ++ (if d % 4 = 1 ∧ n % 4 = 0 then [4*d] else []) ++
    (if n % 8 = 0 then [8*d] else [])

theorem sorted_prod_props : ∀ (S : List ℕ), S.Pairwise (· < ·) → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    Squarefree S.prod ∧ Odd S.prod ∧ ∀ n, (∀ p ∈ S, p ∣ n) → S.prod ∣ n
  | [], _, _ => by simp
  | p :: S, hS, hP => by
    simp only [List.pairwise_cons] at hS
    simp only [List.mem_cons, forall_eq_or_imp] at hP
    obtain ⟨h1, h2, h3⟩ := sorted_prod_props S hS.2 hP.2
    have hp := hP.1.1
    have hcop : Nat.Coprime p S.prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes hp (hP.2 q hq).1).mpr (ne_of_lt (hS.1 q hq))
    simp only [List.prod_cons]
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, h1⟩, ?_, ?_⟩
    · exact Nat.odd_mul.mpr ⟨hp.odd_of_ne_two hP.1.2, h2⟩
    · intro n hn
      simp only [List.mem_cons, forall_eq_or_imp] at hn
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hn.1 (h3 n hn.2)

theorem sqf_mem {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (d : ℕ) :
    d ∈ sqfDivs fs ↔ d ∣ n ∧ Odd d ∧ Squarefree d := by
  have hpf := h.primeFactors
  unfold sqfDivs
  rw [List.mem_map]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [List.mem_sublists] at hS
    have hsub : S.Sublist (fs.map Prod.fst) := hS.trans (List.filter_sublist)
    have hpw : S.Pairwise (· < ·) := h.1.sublist hsub
    have hP : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
      intro p hp
      have hp' := hS.subset hp
      simp only [oddPrimes, List.mem_filter, List.mem_map, bne_iff_ne, ne_eq] at hp'
      obtain ⟨⟨pe, hpe, rfl⟩, h2⟩ := hp'
      exact ⟨h.prime pe hpe, h2⟩
    obtain ⟨h1, h2, h3⟩ := sorted_prod_props S hpw hP
    refine ⟨h3 n fun p hp => ?_, h2, h1⟩
    have : p ∈ n.primeFactors := by
      rw [hpf, List.mem_toFinset]; exact hsub.subset hp
    exact Nat.dvd_of_mem_primeFactors this
  · rintro ⟨hdn, hodd, hsq⟩
    refine ⟨(oddPrimes fs).filter (fun p => p ∣ d), List.mem_sublists.mpr List.filter_sublist, ?_⟩
    have hnd : ((oddPrimes fs).filter (fun p => p ∣ d)).Nodup :=
      (h.nodup.sublist List.filter_sublist).sublist List.filter_sublist
    have hpt := List.prod_toFinset id hnd
    simp only [List.map_id] at hpt
    rw [← hpt]
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    congr 1
    ext p
    simp only [List.mem_toFinset, List.mem_filter, oddPrimes, List.mem_map, bne_iff_ne,
      ne_eq, decide_eq_true_eq, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨pe, hpe, rfl⟩, -⟩, hpd⟩
      exact ⟨h.prime pe hpe, hpd, hsq.ne_zero⟩
    · rintro ⟨hp, hpd, -⟩
      have hpn : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdn, h.pos.ne'⟩
      rw [hpf, List.mem_toFinset, List.mem_map] at hpn
      refine ⟨⟨hpn, ?_⟩, hpd⟩
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)

theorem odd_mul_dvd_iff {d k n : ℕ} (hd : Odd d) (hk : k = 4 ∨ k = 8) :
    k * d ∣ n ↔ d ∣ n ∧ k ∣ n := by
  constructor
  · intro hdv
    exact ⟨(Dvd.intro_left k rfl).trans hdv, (Dvd.intro d rfl).trans hdv⟩
  · rintro ⟨h1, h2⟩
    have hc : Nat.Coprime k d := by
      rcases hk with rfl | rfl
      · exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hd)
      · exact Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr hd)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 h1

theorem dvd_fund_iff (n D : ℕ) (hn : 0 < n) :
    (D ∣ n ∧ Int.IsFundamentalDiscr (-(D:ℤ)) ∧ 0 < D) ↔
    ∃ d : ℕ, d ∣ n ∧ Odd d ∧ Squarefree d ∧
      ((D=d ∧ d%4=3) ∨ (D=4*d ∧ d%4=1 ∧ 4 ∣ n) ∨ (D=8*d ∧ 8 ∣ n)) := by
  rw [fund_iff]
  constructor
  · rintro ⟨hDn, ⟨d, hodd, hsq, hD⟩, hD0⟩
    rcases hD with ⟨rfl, h3⟩ | ⟨rfl, h1⟩ | rfl
    · exact ⟨D, hDn, hodd, hsq, Or.inl ⟨rfl, h3⟩⟩
    · have := (odd_mul_dvd_iff hodd (Or.inl rfl)).mp hDn
      exact ⟨d, this.1, hodd, hsq, Or.inr (Or.inl ⟨rfl, h1, this.2⟩)⟩
    · have := (odd_mul_dvd_iff hodd (Or.inr rfl)).mp hDn
      exact ⟨d, this.1, hodd, hsq, Or.inr (Or.inr ⟨rfl, this.2⟩)⟩
  · rintro ⟨d, hdn, hodd, hsq, hD⟩
    have hd0 : 0 < d := hodd.pos
    rcases hD with ⟨rfl, h3⟩ | ⟨rfl, h1, h4⟩ | ⟨rfl, h8⟩
    · exact ⟨hdn, ⟨D, hodd, hsq, Or.inl ⟨rfl, h3⟩⟩, hd0⟩
    · exact ⟨(odd_mul_dvd_iff hodd (Or.inl rfl)).mpr ⟨hdn, h4⟩,
        ⟨d, hodd, hsq, Or.inr (Or.inl ⟨rfl, h1⟩)⟩, by omega⟩
    · exact ⟨(odd_mul_dvd_iff hodd (Or.inr rfl)).mpr ⟨hdn, h8⟩,
        ⟨d, hodd, hsq, Or.inr (Or.inr rfl)⟩, by omega⟩

theorem disc_mem {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (D : ℕ) :
    (D ∈ n.divisors ∧ Int.IsFundamentalDiscr (-(D:ℤ))) ↔ D ∈ discGen n fs := by
  have hn := h.pos
  have e1 : (D ∈ n.divisors ∧ Int.IsFundamentalDiscr (-(D:ℤ))) ↔
      (D ∣ n ∧ Int.IsFundamentalDiscr (-(D:ℤ)) ∧ 0 < D) := by
    rw [Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hf⟩
      exact ⟨hd, hf, Nat.pos_of_ne_zero (by rintro rfl; exact hf.ne_zero (by simp))⟩
    · rintro ⟨hd, hf, -⟩; exact ⟨⟨hd, hn.ne'⟩, hf⟩
  rw [e1, dvd_fund_iff n D hn]
  unfold discGen
  simp only [List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨d, hdn, hodd, hsq, hD⟩
    refine ⟨d, (sqf_mem h d).mpr ⟨hdn, hodd, hsq⟩, ?_⟩
    rcases hD with ⟨rfl, h3⟩ | ⟨rfl, h1, h4⟩ | ⟨rfl, h8⟩
    · left; left; simp [h3]
    · left; right
      have : n % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
      simp [h1, this]
    · right
      have : n % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
      simp [this]
  · rintro ⟨d, hd, hD⟩
    obtain ⟨hdn, hodd, hsq⟩ := (sqf_mem h d).mp hd
    refine ⟨d, hdn, hodd, hsq, ?_⟩
    rcases hD with (hD | hD) | hD
    · split_ifs at hD with h3
      · simp at hD; exact Or.inl ⟨hD, h3⟩
      · simp at hD
    · split_ifs at hD with h1
      · simp at hD; exact Or.inr (Or.inl ⟨hD, h1.1, Nat.dvd_of_mod_eq_zero h1.2⟩)
      · simp at hD
    · split_ifs at hD with h8
      · simp at hD; exact Or.inr (Or.inr ⟨hD, Nat.dvd_of_mod_eq_zero h8⟩)
      · simp at hD

theorem filter_eq {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) [DecidablePred fun D : ℕ =>
    Int.IsFundamentalDiscr (-(D:ℤ))] :
    n.divisors.filter (fun D : ℕ => Int.IsFundamentalDiscr (-(D:ℤ))) = (discGen n fs).toFinset := by
  ext D
  rw [Finset.mem_filter, List.mem_toFinset, disc_mem h]

end Paper60.FullScanWork.Disc69
