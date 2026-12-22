import FibreDegree
import FibreFinite
import FibreIsoForget
import FibreLevelOneIso
import HeckePair
import Paper60Sections
import Paper60Criterion
import MarkedAgreement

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
