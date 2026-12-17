import Desingularization.WeakFactorization.ToricBasisUpdate.Generators
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def RefinedMonomialIsUnit {X : ToricChart k K} (T0 : ToricBasis X) (Tc : Finset (BasisIndex T0)) (t0 : BasisIndex T0) (R' : Subalgebra k K) :
    BasisIndex T0 → Prop := fun t => _root_.Desingularization.LogRegularModels.IsUnitIn R' (X.monomial (updatedVector T0 Tc t0 t))

theorem subalgebra_smul_eq_mul {R : Subalgebra k K} (r : R) (y : K) : r • y = (r : K) * y := rfl

section
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
  (Tc : Finset (BasisIndex T.toToricBasis)) (R' : Subalgebra k K)

theorem center_induction (hC : CoordinatesWithCenter T.toToricBasis Tc C R) {Q : K → Prop} (hmem : ∀ t ∈ Tc, Q (generator T t))
    (h0 : Q 0) (hadd : ∀ x y, Q x → Q y → Q (x + y)) (hsm : ∀ r ∈ R, ∀ x, Q x → Q (r * x)) :
    ∀ x ∈ C R, Q x := by
  intro x hx
  have hCR : C R = _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' T.toToricBasis.exponentVectors '' (Tc : Set (BasisIndex T.toToricBasis))) := hC.2.2
  rw [hCR, _root_.Desingularization.LogRegularModels.spanIn.eq_1] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, ⟨t, ht, rfl⟩, rfl⟩ := hy
    exact hmem t ht
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul r y _ hy => exact hsm r r.2 y hy

private theorem nonUnits_iff {S : Subalgebra k K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits S ↔ x ∈ S ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn S x := by
  rw [_root_.Desingularization.LogRegularModels.nonUnits.eq_1, Set.mem_ofPred_eq]

private theorem isUnitIn_iff {S : Subalgebra k K} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn S x ↔ x ∈ S ∧ x ≠ 0 ∧ x⁻¹ ∈ S := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1]

private theorem dominates_iff {S' S : Subalgebra k K} :
    _root_.Desingularization.LogRegularModels.Dominates S' S ↔ S ≤ S' ∧ _root_.Desingularization.LogRegularModels.nonUnits S ⊆ _root_.Desingularization.LogRegularModels.nonUnits S' := by
  rw [_root_.Desingularization.LogRegularModels.Dominates.eq_1]

private theorem nonUnits_add_mem {S : Subalgebra k K} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) {a b : K}
    (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits S) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits S) : a + b ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
  rw [mem_nonUnits_iff_mem_span hl, _root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe] at ha hb ⊢
  exact Submodule.add_mem _ ha hb

private theorem nonUnits_mul_mem {S : Subalgebra k K} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) {r x : K}
    (hr : r ∈ S) (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits S) : r * x ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
  rw [mem_nonUnits_iff_mem_span hl, _root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe] at hx ⊢
  exact Submodule.smul_mem _ (⟨r, hr⟩ : S) hx

theorem exists_center_index_isUnitIn_div (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') {j : K}
    (hj : j ∈ C R) (hj0 : j ≠ 0) (hdivj : ∀ x ∈ C R, x / j ∈ R') : ∃ t0 ∈ Tc, _root_.Desingularization.LogRegularModels.IsUnitIn R' (generator T t0 / j) := by
  by_contra hne'
  have hne : ∀ t ∈ Tc, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (generator T t / j) := fun t ht h => hne' ⟨t, ht, h⟩
  have hRR' : R ≤ R' := (dominates_iff.1 hdom).1
  have key : ∀ x ∈ C R, x / j ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
    refine center_induction T Tc hC (Q := fun x => x / j ∈ _root_.Desingularization.LogRegularModels.nonUnits R') ?_ ?_ ?_ ?_
    · intro t ht
      exact nonUnits_iff.2 ⟨hdivj _ (generator_mem_center T Tc hC ht), hne t ht⟩
    · rw [zero_div]
      exact nonUnits_iff.2 ⟨R'.zero_mem, fun h => (isUnitIn_iff.1 h).2.1 rfl⟩
    · intro x y hx hy
      rw [add_div]
      exact nonUnits_add_mem hl hx hy
    · intro r hr x hx
      rw [mul_div_assoc]
      exact nonUnits_mul_mem hl (hRR' hr) hx
  have h1 := key j hj
  rw [div_self hj0] at h1
  exact (nonUnits_iff.1 h1).2 (isUnitIn_iff.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩)

theorem div_generator_mem_of_isUnitIn {t0 : BasisIndex T.toToricBasis} {j : K} (hj0 : j ≠ 0) (hdivj : ∀ x ∈ C R, x / j ∈ R')
    (hu0 : _root_.Desingularization.LogRegularModels.IsUnitIn R' (generator T t0 / j)) : ∀ x ∈ C R, x / generator T t0 ∈ R' := by
  intro x hx
  have hu := isUnitIn_iff.1 hu0
  have hg : generator T t0 ≠ 0 := monomial_ne_zero X _
  have e : x / generator T t0 = x / j * (generator T t0 / j)⁻¹ := by
    field_simp
  rw [e]
  exact R'.mul_mem (hdivj x hx) hu.2.2

variable {t0 : BasisIndex T.toToricBasis}

theorem newMonomial_classification (hOK : GoodChart X) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) (ht0 : t0 ∈ Tc)
    (hdg : ∀ x ∈ C R, x / generator T t0 ∈ R') (t : BasisIndex T.toToricBasis) :
    (updatedKind T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') t ≠ 2 → X.monomial (updatedVector T.toToricBasis Tc t0 t) ∈ _root_.Desingularization.LogRegularModels.nonUnits R') ∧
    (updatedKind T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') t = 2 → _root_.Desingularization.LogRegularModels.IsUnitIn R' (X.monomial (updatedVector T.toToricBasis Tc t0 t))) := by
  have hRR' : R ≤ R' := (dominates_iff.1 hdom).1
  have hNN : _root_.Desingularization.LogRegularModels.nonUnits R ⊆ _root_.Desingularization.LogRegularModels.nonUnits R' := (dominates_iff.1 hdom).2
  have hTc := kind_ne_two_of_coordinates T Tc hC
  by_cases htt : t = t0
  · rw [htt, updatedVector_pivot, updatedKind_pivot]
    exact ⟨fun _ => hNN (generator_mem_nonUnits T t0 (hTc t0 ht0)), fun h => absurd h (by decide)⟩
  · by_cases hU : t ∈ Tc ∧ RefinedMonomialIsUnit T.toToricBasis Tc t0 R' t
    · rw [updatedKind_eq_two T.toToricBasis Tc t0 htt hU]
      exact ⟨fun h => absurd rfl h, fun _ => hU.2⟩
    · rw [updatedKind_of_ne T.toToricBasis Tc t0 htt hU]
      by_cases hTt : t ∈ Tc
      · have hnotU : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (X.monomial (updatedVector T.toToricBasis Tc t0 t)) := fun h => hU ⟨hTt, h⟩
        refine ⟨fun _ => nonUnits_iff.2 ⟨?_, hnotU⟩, fun h => absurd h (hTc t hTt)⟩
        rw [updatedVector_of_mem T.toToricBasis Tc t0 hTt htt, monomial_sub]
        exact hdg _ (generator_mem_center T Tc hC hTt)
      · rw [updatedVector_of_not_mem T.toToricBasis Tc t0 hTt]
        exact ⟨fun h => hNN (generator_mem_nonUnits T t h), fun h => isUnitIn_mono hRR' (generator_isUnitIn T hOK t h)⟩

theorem newVector_mem_refinedCone (ht0 : t0 ∈ Tc) (U : BasisIndex T.toToricBasis → Prop) (t : BasisIndex T.toToricBasis) :
    updatedVector T.toToricBasis Tc t0 t ∈ (updatedBasis T.toToricBasis Tc t0 U ht0).toricBasis.exponentSet := by
  rw [KindedBasis.toricBasis_weightZeroMonoid, Set.mem_ofPred_eq]
  refine ⟨(updatedBasis T.toToricBasis Tc t0 U ht0).weight_vector_eq_zero t, fun t' _ => ?_⟩
  show 0 ≤ updatedCoefficient T.toToricBasis Tc t0 t' (updatedVector T.toToricBasis Tc t0 t)
  rw [updatedCoefficient_updatedVector T.toToricBasis Tc t0 ht0]
  split_ifs <;> norm_num

theorem cone_subset_refinedCone (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (ht0 : t0 ∈ Tc) (U : BasisIndex T.toToricBasis → Prop) :
    T.exponentSet ⊆ (updatedBasis T.toToricBasis Tc t0 U ht0).toricBasis.exponentSet := by
  intro m hm
  have h := (mem_weightZeroMonoid_iff_originalKind T.toToricBasis m).1 hm
  rw [KindedBasis.toricBasis_weightZeroMonoid, Set.mem_ofPred_eq]
  exact ⟨h.1, fun t ht => updatedCoefficient_nonneg T.toToricBasis Tc t0 (U := U) (kind_ne_two_of_coordinates T Tc hC) m h.2 t ht⟩

theorem monomial_newVector_mem_toricAlgebra (ht0 : t0 ∈ Tc) (U : BasisIndex T.toToricBasis → Prop) (t : BasisIndex T.toToricBasis) :
    X.monomial (updatedVector T.toToricBasis Tc t0 t) ∈ X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 U ht0).toricBasis.exponentSet := by
  rw [ToricChart.adjoinMonomials.eq_1]
  exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, newVector_mem_refinedCone T Tc ht0 U t, rfl⟩)

private theorem le_of_mem_spec' {A S : Subalgebra k K} (h : S ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ S := by
  rw [_root_.Desingularization.LogRegularModels.spec.eq_1, Set.mem_ofPred_eq] at h
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1]
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem toricAlgebra_le_of_dominates (hOK : GoodChart X) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) (ht0 : t0 ∈ Tc)
    (hdg : ∀ x ∈ C R, x / generator T t0 ∈ R') :
    X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0).toricBasis.exponentSet ≤ R' := by
  have hRR' : R ≤ R' := (dominates_iff.1 hdom).1
  have hAR : X.adjoinMonomials T.toToricBasis.exponentSet ≤ R := le_of_mem_spec' T.localized
  rw [ToricChart.adjoinMonomials.eq_1, Algebra.adjoin_le_iff]
  rintro x (hx | ⟨m, hm, rfl⟩)
  · refine hRR' (hAR ?_)
    rw [ToricChart.adjoinMonomials.eq_1]
    exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  · show X.monomial m ∈ R'
    rw [KindedBasis.toricBasis_weightZeroMonoid, Set.mem_ofPred_eq] at hm
    obtain ⟨hw, hc⟩ := hm
    rw [eq_sum_updatedCoefficient_smul T.toToricBasis Tc t0 ht0 m hw, monomial_sum_smul]
    refine Subalgebra.prod_mem _ (fun t _ => ?_)
    have hcl := newMonomial_classification T Tc R' hOK hC hdom ht0 hdg t
    by_cases h2 : updatedKind T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') t = 2
    · exact zpow_mem_of_isUnitIn (hcl.2 h2) _
    · exact zpow_mem_of_nonneg (nonUnits_iff.1 (hcl.1 h2)).1 (hc t h2)

end

end Desingularization.WeakFactorization.ToricBasisUpdate
