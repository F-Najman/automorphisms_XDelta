import FibreDegree
import FibreFinite
import FibreIsoForget
import FibreLevelOneIso
import HeckePair
import Paper60Sections
import Paper60Criterion
import MarkedAgreement
import Paper60Maps
import L82Summary
import L82LastOrders
import RMAll
import SFAll

/-!
# Paper 60 · the marked moduli companion

Umbrella for the joint-stage companion `companions/moduli`. It imports every module of this
directory. See `README.md` for the groups of files and their authors.

* Finite fibres of the j-line (Claude): places of `F_Δ` over `j = a` and isomorphism classes of
  marked pairs, with the Galois, diamond and forgetful actions, ramification and degree.
* Arithmetic comparison and Lemma 5.4 (Codex): the rational marked curve, its geometric points,
  the weighted Hecke comparison and the ramification bound.
* Geometric CM comparison (Codex).
* §3 and Lemmas 5.3 and 5.5 on the marked curve (Codex).
* Proposition 4.1 and Theorem 5.6 on the marked curve (Codex).
* Theorem 1.1 and Corollaries 1.2, 1.3, 10.4 and 10.6 on the marked curve (Claude), and their
  agreement with the criterion's modularity predicate (Codex).
* The compact forgetful morphism, Lemmas 5.2 and 8.2 and Propositions 6.10 and 9.1 (Codex).
* Applications of Lemma 8.2 to the curves marked a) and b) in Table 1 (Claude Opus workers);
  `audit/L82Endpoints.lean` lists their reports. `L82LastOrders` (Codex) completes N = 75 and 192.
* Table 2, Lemma 10.3, the counts and scan statistics of §§7–8 and §10, and Remarks 8.1, 8.3 and 9.3
  (Claude Opus workers, `RMAll`); `audit/RMEndpoints.lean` lists their reports.
* The bounded failure of the §§7–8 scan on 79 of the 87 printed curves, the CM bounds 236, 392 and 428 of §7
  and the trace example at N = 25 (Claude Opus workers, `SFAll`); `audit/SFEndpoints.lean` lists their reports.
-/

#print axioms Paper60.Descent.coarse_fibre_equiv_isoClasses_all
#print axioms Paper60.Descent.fibres_equivariant
#print axioms Paper60.Descent.fibres_forget
#print axioms Paper60.Descent.degree_eq_index
#print axioms Paper60.Descent.finite_fibre_unramified
#print axioms Paper60.Descent.levelOne_galois
#print axioms Paper60.Descent.generic_marked_field_bar
#print axioms Paper60.Descent.twisted_generation
#print axioms Paper60.Weber.arithmetic_descent
#print axioms Paper60.Weber.moduli_ramification
#print axioms Paper60.Weighted.marked_birational
#print axioms Paper60.CMComparison.geometric_cm_comparison
#print axioms Paper60.Twist.lemma31a_twist
#print axioms Paper60.Twist.lemma31b
#print axioms Paper60.SectionThree.geometric32
#print axioms Paper60.Fixed.lemma33_geometric
#print axioms Paper60.SectionThree.corollary34
#print axioms Paper60.SectionThree.marked34
#print axioms Paper60.SectionThree.geometric35
#print axioms Paper60.SectionThree.simultaneous
#print axioms Paper60.OneCorrespondence.lemma53
#print axioms Paper60.OneCorrespondence.lemma55
#print axioms Paper60.OneCorrespondence.image_pair
#print axioms Paper60.Criterion.proposition41
#print axioms Paper60.Criterion.proposition41_divisors
#print axioms Paper60.Criterion.proposition41_basis
#print axioms Paper60.Criterion.finite_fibre
#print axioms Paper60.Criterion.theorem56_marked
#print axioms Paper60.Criterion.theorem56
#print axioms Paper60.Criterion.theorem56_basis
#print axioms Paper60.Criterion.normalizer_coset
#print axioms Paper60.Criterion.paper60_criterion
#print axioms Paper60.MarkedCurve.theorem11
#print axioms Paper60.MarkedCurve.corollary12
#print axioms Paper60.MarkedCurve.corollary13
#print axioms Paper60.MarkedCurve.corollary104
#print axioms Paper60.MarkedCurve.corollary106
#print axioms Paper60.MarkedCurve.exceptional_index_two
#print axioms Paper60.MarkedCurve.mul_def
#print axioms Paper60.MarkedCurve.isModular_iff_push
#print axioms Paper60.MarkedCurve.isModular_iff_criterion
#print axioms Paper60.MarkedCurve.criterion_on_marked
#print axioms Paper60.Forget.forgetful
#print axioms Paper60.Forget.exists_forgetful
#print axioms Paper60.Forget.exists_proposition91
#print axioms Paper60.Forget.forget_galois
#print axioms Paper60.Forget.diamond_over
#print axioms Paper60.Forget.identity
#print axioms Paper60.Forget.composition
#print axioms Paper60.Forget.proposition91
#print axioms Paper60.Forget.lemma52
#print axioms Paper60.Forget.corollary12
#print axioms Paper60.Forget.corollary104
#print axioms Paper60.Forget.Images.pullback_range_eq_norm_range
#print axioms Paper60.Forget.Images.complement_range_eq_span_nontrivial_diamond_eigenvectors
#print axioms Paper60.Forget.Blocks.Cut.exhaust
#print axioms Paper60.Forget.Blocks.shared_exists
#print axioms Paper60.Forget.lemma82a
#print axioms Paper60.Forget.lemma82b
#print axioms Paper60.Forget.lemma82
#print axioms Paper60.OggPort.Scan.Exact.proposition610
#print axioms Paper60.OggPort.Scan.Exact.checked_6912
#print axioms Paper60.OggPort.Scan.Exact.total_proper
