import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound.LeastExponents
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.LogLaurentMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma dl_unitsProd_eq {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) :
    ((∏ i, C.e i ^ ((a i : ℤ)) : Kˣ) : K) = monomial C a := by
  rw [Units.coe_prod]
  unfold monomial
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

private lemma dl_natCast_mem_Q {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (a : Fin C.r → ℕ) :
    (fun i => (a i : ℤ)) ∈ C.Q := by
  unfold SncCoordinates at hC
  exact (hC _).2 fun i => Int.natCast_nonneg _

theorem monomial_mem {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (a : Fin C.r → ℕ) :
    monomial C a ∈ R := by
  by_cases ha : a = 0
  · subst ha
    rw [show monomial C 0 = 1 by simp [monomial]]
    exact R.one_mem
  · have hmem : monomial C a ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      unfold _root_.Desingularization.LogRegularModels.spanIn
      apply Submodule.subset_span
      left
      refine ⟨fun i => (a i : ℤ), dl_natCast_mem_Q C hC a, ?_, (dl_unitsProd_eq C a).symm⟩
      intro h0
      apply ha
      funext i
      have h1 := congrFun h0 i
      simp only [Pi.zero_apply, Nat.cast_eq_zero] at h1
      simpa using h1
    unfold _root_.Desingularization.LogRegularModels.nonUnits at hmem
    exact hmem.1

theorem monomial_add {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a b : Fin C.r → ℕ) :
    monomial C (a + b) = monomial C a * monomial C b := by
  unfold monomial
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_eq_mul_of_le {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) {a b : Fin C.r → ℕ} (h : b ≤ a) :
    monomial C a = monomial C b * monomial C (a - b) := by
  rw [← monomial_add]
  congr 1
  funext i
  have : b i ≤ a i := h i
  simp only [Pi.add_apply, Pi.sub_apply]
  omega

theorem monomial_ne_zero {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) : monomial C a ≠ 0 := by
  unfold monomial
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (C.e i).ne_zero

theorem monomial_mem_span_of_le {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) {a b : Fin C.r → ℕ}
    (h : b ≤ a) : monomial C a ∈ _root_.Desingularization.LogRegularModels.spanIn R {monomial C b} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [monomial_eq_mul_of_le C h, mul_comm]
  have hm : monomial C (a - b) ∈ R := monomial_mem C hC _
  have hs := Submodule.smul_mem (Submodule.span R {monomial C b}) (⟨_, hm⟩ : R)
    (Submodule.subset_span (Set.mem_singleton (monomial C b)))
  simpa [Subalgebra.smul_def, smul_eq_mul] using hs

theorem span_monomials_eq_of_least {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) {T : Set (Fin C.r → ℕ)}
    {b : Fin C.r → ℕ} (hb : b ∈ T) (hle : ∀ a ∈ T, b ≤ a) : _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' T) = _root_.Desingularization.LogRegularModels.spanIn R {monomial C b} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact monomial_mem_span_of_le C hC (hle a ha)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨b, hb, rfl⟩

theorem dickson_lemma {r : ℕ} (T : Set (Fin r → ℕ)) : ∃ B ⊆ T, B.Finite ∧ ∀ a ∈ T, ∃ b ∈ B, b ≤ a := by
  have hT : T.IsPWO :=
    (Set.IsPWO.pi (fun _ : Fin r => Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ))).mono
      (fun x _ => Set.mem_univ_pi.2 fun _ => Set.mem_univ _)
  refine ⟨{x | Minimal (· ∈ T) x}, fun x hx => hx.prop, ?_, ?_⟩
  · exact (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (hT.mono fun x hx => hx.prop)
  · intro a ha
    obtain ⟨b, hba, hb⟩ := hT.exists_le_minimal ha
    exact ⟨b, hb, hba⟩

def allExponents {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set (Fin P.coordinates.r → ℕ) :=
  P.initialSize ∪ ⋃ j, P.size j

theorem exponents_subset_allExponents {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (j : Fin P.coefficient') : P.size j ⊆ allExponents P := by
  unfold allExponents
  exact Set.subset_union_of_subset_right (Set.subset_iUnion (fun j => P.size j) j) _

private lemma dl_inv_mul_mem_span {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C)
    {S : Set (Fin C.r → ℕ)} {c : Fin C.r → ℕ} (hcS : c ∉ S) (hle : ∀ a ∈ S, c ≤ a) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' S)) :
    (monomial C c)⁻¹ * x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have hca : c ≤ a := hle a ha
    rw [monomial_eq_mul_of_le C hca, ← mul_assoc, inv_mul_cancel₀ (monomial_ne_zero C c), one_mul]
    apply Submodule.subset_span
    left
    refine ⟨fun i => ((a - c) i : ℤ), dl_natCast_mem_Q C hC _, ?_, (dl_unitsProd_eq C _).symm⟩
    intro h0
    apply hcS
    have hac : a = c := by
      funext i
      have h1 := congrFun h0 i
      have h2 : c i ≤ a i := hca i
      simp only [Pi.sub_apply, Pi.zero_apply, Nat.cast_eq_zero] at h1
      omega
    exact hac ▸ ha
  | zero => simp
  | add y z _ _ hy hz =>
    rw [mul_add]
    exact add_mem hy hz
  | smul r y _ hy =>
    have := Submodule.smul_mem _ r hy
    rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢
    rw [mul_left_comm]
    exact this

theorem mem_hullIndices_iff_least (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hE : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R) (P : LogMonomialPresentation π II R)
    (hMeq : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' allExponents P)) {c : Fin P.coordinates.r → ℕ} (hc : c ∈ allExponents P)
    (hleast : ∀ a ∈ allExponents P, c ≤ a) (j : Fin P.coefficient') : j ∈ hullIndices P ↔ c ∈ P.size j := by
  have hall : _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' allExponents P) =
      _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates c} :=
    span_monomials_eq_of_least P.coordinates P.snc hc hleast
  unfold hullIndices
  rw [Set.mem_ofPred_eq, hMeq, hall]
  constructor
  · intro hspan
    by_contra hcj
    have hmc : monomial P.coordinates c ∈
        _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) := by
      rw [hspan]
      unfold _root_.Desingularization.LogRegularModels.spanIn
      exact Submodule.subset_span (Set.mem_singleton _)
    have hx := dl_inv_mul_mem_span P.coordinates P.snc hcj
      (fun a ha => hleast a (exponents_subset_allExponents P j ha)) hmc
    rw [inv_mul_cancel₀ (monomial_ne_zero _ c)] at hx
    unfold _root_.Desingularization.LogRegularModels.nonUnits at hx
    apply hx.2
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  · intro hcj
    exact span_monomials_eq_of_least P.coordinates P.snc hcj
      (fun a ha => hleast a (exponents_subset_allExponents P j ha))

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
