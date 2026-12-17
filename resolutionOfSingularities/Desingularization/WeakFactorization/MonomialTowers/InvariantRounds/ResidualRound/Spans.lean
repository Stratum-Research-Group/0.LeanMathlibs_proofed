import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualConditions
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.PointsAndSubspaces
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

theorem span_subset_span_of_subset_span {R : Subalgebra k K} {A B : Set K} (h : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at h hx ⊢
  exact (Submodule.span_le.mpr h) hx

theorem span_mono {R : Subalgebra k K} {A B : Set K} (h : A ⊆ B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.span_mono h

theorem subset_span {R : Subalgebra k K} (A : Set K) : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R A := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span

private theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (A : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R' A := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨(r : K), h r.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

private theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (A : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R A) = _root_.Desingularization.LogRegularModels.spanIn R' A := by
  apply Set.Subset.antisymm
  · exact span_subset_span_of_subset_span (spanIn_subset_spanIn_of_le h A)
  · exact span_mono (subset_span A)

private theorem mul_mem_spanIn {R : Subalgebra k K} {A : Set K} {b a : K} (hb : b ∈ R)
    (ha : a ∈ _root_.Desingularization.LogRegularModels.spanIn R A) : b * a ∈ _root_.Desingularization.LogRegularModels.spanIn R A := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at ha ⊢
  exact Submodule.smul_mem _ (⟨b, hb⟩ : R) ha

theorem span_iUnion_span_of_le {R R' : Subalgebra k K} (h : R ≤ R') {ι : Type*} (S : ι → Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (⋃ t, _root_.Desingularization.LogRegularModels.spanIn R (S t)) = _root_.Desingularization.LogRegularModels.spanIn R' (⋃ t, S t) := by
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    refine Set.iUnion_subset fun t => ?_
    exact (spanIn_subset_spanIn_of_le h _).trans (span_mono (Set.subset_iUnion S t))
  · exact span_mono (Set.iUnion_mono fun t => subset_span (S t))

theorem residualSpansAgree_trans {π0 II0 π1 II1 π2 II2 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R2 R1 R0 : Subalgebra k K}
    (h21 : ResidualSpansAgree π1 II1 π2 II2 R2 R1) (h10 : ResidualSpansAgree π0 II0 π1 II1 R1 R0) (P1 : LogMonomialPresentation π1 II1 R1)
    (hle : R1 ≤ R2) : ResidualSpansAgree π0 II0 π2 II2 R2 R0 := by
  intro P2 P0
  rw [h21 P2 P1, ← spanIn_spanIn_of_le hle, h10 P1 P0, spanIn_spanIn_of_le hle]

theorem residualSpansAgree_congr {π II π' I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' R : Subalgebra k K} (h : I R' = I' R')
    (hr : ResidualSpansAgree π II π' I R' R) : ResidualSpansAgree π II π' I' R' R := by
  intro P' P
  have e := hr (LogMonomialPresentation.castIdeal h.symm P') P
  rw [residualExponents_castIdeal_symm h P'] at e
  exact e

def ControlledByBase (X0 : _root_.Desingularization.LogRegularModels.Model k K) (π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  RoundInput X D I ρ₀ ∧ Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X X0 ∧ (∀ R ∈ X, D R ⊆ _root_.Desingularization.LogRegularModels.pullback X0 π0 R) ∧
  ∀ R ∈ X, InNonMonomialLocus D I ρ₀ R → ∃ R0 ∈ X0, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ InNonMonomialLocus π0 II0 ρ₀ R0 ∧ ResidualSpansAgree π0 II0 D I R R0

theorem controlledByBase_congr {X0 : _root_.Desingularization.LogRegularModels.Model k K} {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} {X : _root_.Desingularization.LogRegularModels.Model k K} {D I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ X, I R = I' R) (hc : ControlledByBase X0 π0 II0 ρ₀ X D I) : ControlledByBase X0 π0 II0 ρ₀ X D I' := by
  obtain ⟨hin, hlies, hsub, hloc⟩ := hc
  refine ⟨roundInput_congr h hin, hlies, hsub, ?_⟩
  intro R hR hnm
  obtain ⟨R0, hR0, hd, hnm0, hrs⟩ := hloc R hR ((inNonMonomialLocus_congr_iff (h R hR)).mpr hnm)
  exact ⟨R0, hR0, hd, hnm0, residualSpansAgree_congr (h R hR) hrs⟩

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem controlledByBase_self (hNI : ResidualExponentsIntrinsic k) {X0 : _root_.Desingularization.LogRegularModels.Model k K} {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin : RoundInput X0 π0 II0 ρ₀) :
    ControlledByBase X0 π0 II0 ρ₀ X0 π0 II0 := by
  refine ⟨hin, ?_, ?_, ?_⟩
  · intro R hR
    exact ⟨R, hR, TowerComposition.dominates_refl R⟩
  · intro R hR x hx
    unfold _root_.Desingularization.LogRegularModels.pullback
    exact subset_span _ ⟨R, hR, TowerComposition.dominates_refl R, hx⟩
  · intro R hR hnm
    refine ⟨R, hR, TowerComposition.dominates_refl R, hnm, ?_⟩
    intro P' P
    exact (hNI K X0 π0 II0 R P' P hin.1 hR (hin.2.2.2.1 R hR) hnm.1).2

theorem controlledByBase_blowup (hN : ResidualSpansUnderBlowup k) {X0 : _root_.Desingularization.LogRegularModels.Model k K} {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {D I C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hc : ControlledByBase X0 π0 II0 ρ₀ X D I) (hC : IsPermissibleCenter X D C)
    (hO : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X D C) (hB : ∀ R ∈ X, (1 : K) ∉ C R → BoundaryCenter D C R) :
    ControlledByBase X0 π0 II0 ρ₀ (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal D C)) (_root_.Desingularization.LogRegularModels.pullback X I) := by
  obtain ⟨hin, hlies, hsub, hloc⟩ := hc
  obtain ⟨hin', hloc'⟩ := hN K X D I C ρ₀ hin hC hO hB
  refine ⟨hin', ?_, ?_, ?_⟩
  · intro R' hR'
    obtain ⟨-, R, hR, hd⟩ := TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR'
    obtain ⟨R0, hR0, hd0⟩ := hlies R hR
    exact ⟨R0, hR0, TowerComposition.dominates_trans hd hd0⟩
  · intro R' hR'
    unfold _root_.Desingularization.LogRegularModels.pullback
    apply span_subset_span_of_subset_span
    rintro f ⟨R1, hR1, hd1, hf⟩
    refine spanIn_subset_spanIn_of_le hd1.1 _ ?_
    unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal at hf
    refine span_subset_span_of_subset_span ?_ hf
    rintro g ⟨a, ha, b, hb, rfl⟩
    rw [mul_comm]
    refine mul_mem_spanIn ((hC.1.2 R1 hR1).1 hb) ?_
    have ha' := hsub R1 hR1 ha
    unfold _root_.Desingularization.LogRegularModels.pullback at ha'
    refine span_mono ?_ ha'
    rintro e ⟨R0, hR0, hd0, he⟩
    exact ⟨R0, hR0, TowerComposition.dominates_trans hd1 hd0, he⟩
  · intro R' hR' hnm
    obtain ⟨R, hR, hd, hnmR, hrs⟩ := hloc' R' hR' hnm
    obtain ⟨R0, hR0, hd0, hnm0, hrs0⟩ := hloc R hR hnmR
    obtain ⟨P1⟩ := hin.2.2.1 R hR
    exact ⟨R0, hR0, TowerComposition.dominates_trans hd hd0, hnm0, residualSpansAgree_trans hrs hrs0 P1 hd.1⟩

private theorem exists_valuation_dominates {R : Subalgebra k K}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ _root_.Desingularization.LogRegularModels.Dominates O R := by
  haveI : IsLocalRing R.toSubring := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    rcases hR a.1 a.2 with h | h
    · left
      obtain ⟨-, h0, hinv⟩ := h
      exact isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    · right
      obtain ⟨-, h0, hinv⟩ := h
      exact isUnit_iff_exists_inv.mpr ⟨⟨(1 - a.1)⁻¹, hinv⟩, Subtype.ext (by simpa using mul_inv_cancel₀ h0)⟩
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring ({ toSubring := R.toSubring, isLocalRing := inferInstance } : LocalSubring K)
  rw [LocalSubring.le_def] at hB
  obtain ⟨hle, hloc⟩ := hB
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle (R.algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, fun x hx => hle hx, ?_⟩
  intro f hf
  unfold _root_.Desingularization.LogRegularModels.nonUnits _root_.Desingularization.LogRegularModels.IsUnitIn at hf ⊢
  obtain ⟨hfR, hfu⟩ := hf
  refine ⟨hle hfR, fun ⟨_, h0, hinv⟩ => hfu ⟨hfR, h0, ?_⟩⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfR⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  have hu2 : IsUnit (⟨f, hfR⟩ : R.toSubring) := isUnit_of_map_unit (Subring.inclusion hle) _ hu
  obtain ⟨v, hv⟩ := hu2.exists_right_inv
  have hv' : f * (v : K) = 1 := congrArg Subtype.val hv
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

private theorem pullback_eq_self_of_normal {X : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I)
    {R : Subalgebra k K} (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hR : R ∈ X) :
    _root_.Desingularization.LogRegularModels.pullback X I R = I R := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, hsep⟩ := hX
  have hR' := hR
  rw [hXs, Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem hA
  obtain ⟨S, -, -, -, hS⟩ := hI A (hs A hA) hAX
  obtain ⟨O, hval, hO⟩ := exists_valuation_dominates hRl
  unfold _root_.Desingularization.LogRegularModels.pullback
  apply Set.Subset.antisymm
  · rw [hS R hRA]
    apply span_subset_span_of_subset_span
    rintro g ⟨R1, hR1, hd1, hg⟩
    have e : R1 = R := hsep R1 hR1 R hR O hval (TowerComposition.dominates_trans hO hd1) hO
    subst e
    rw [← hS R1 hRA]
    exact hg
  · intro x hx
    exact subset_span _ ⟨R, hR, TowerComposition.dominates_refl R, hx⟩

private theorem pullback_pullback_of_liesOver {X Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver Y X)
    {R R1 : Subalgebra k K} (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hR1 : R1 ∈ Y)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R R1) :
    _root_.Desingularization.LogRegularModels.pullback Y (_root_.Desingularization.LogRegularModels.pullback X I) R = _root_.Desingularization.LogRegularModels.pullback X I R := by
  unfold _root_.Desingularization.LogRegularModels.pullback
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    rintro f ⟨R2, -, hd2, hf⟩
    refine spanIn_subset_spanIn_of_le hd2.1 _ (span_mono ?_ hf)
    rintro g ⟨R0, hR0, hd0, hg⟩
    exact ⟨R0, hR0, TowerComposition.dominates_trans hd2 hd0, hg⟩
  · apply span_mono
    rintro g ⟨R0, hR0, hd0, hg⟩
    obtain ⟨R0', hR0', hd1⟩ := hY R1 hR1
    obtain ⟨O, hval, hO⟩ := exists_valuation_dominates hRl
    have e : R0 = R0' := hX.2 R0 hR0 R0' hR0' O hval (TowerComposition.dominates_trans hO hd0)
      (TowerComposition.dominates_trans (TowerComposition.dominates_trans hO hd) hd1)
    subst e
    exact ⟨R1, hR1, hd, subset_span _ ⟨R0, hR0, hd1, hg⟩⟩

theorem controlledByBase_along_tower (hN : ResidualSpansUnderBlowup k) {X0 : _root_.Desingularization.LogRegularModels.Model k K} {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0) {X : _root_.Desingularization.LogRegularModels.Model k K} {π I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hc : ControlledByBase X0 π0 II0 ρ₀ X π I) (T : BlowupTower X π)
    (hA : T.ConditionAlpha) (hO : ∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) :
    ∀ i : Fin (T.length + 1), ControlledByBase X0 π0 II0 ρ₀ (T.spaces i) (T.divisors i) (_root_.Desingularization.LogRegularModels.pullback X I) ∧ Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (T.spaces i) X := by
  have hXn : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hc.1.1.is_variety
  have hself : ∀ R ∈ X, I R = _root_.Desingularization.LogRegularModels.pullback X I R := fun R hR =>
    (pullback_eq_self_of_normal hXn hc.1.2.1 (TowerComposition.isLocal_of_mem hXn hR) hR).symm
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [T.space_zero, T.divisor_zero]
    exact ⟨controlledByBase_congr hself hc, fun R hR => ⟨R, hR, TowerComposition.dominates_refl R⟩⟩
  | succ i ih =>
    obtain ⟨ihc, ihl⟩ := ih
    have step := controlledByBase_blowup hN hX0 ihc (T.permissible i) (hO i) (hA i)
    rw [T.blowup i, T.boundary i]
    refine ⟨controlledByBase_congr ?_ step, ?_⟩
    · intro R hR
      obtain ⟨hRl, R1, hR1, hd⟩ := TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR
      exact pullback_pullback_of_liesOver hXn ihl hRl hR1 hd
    · intro R hR
      obtain ⟨-, R1, hR1, hd⟩ := TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR
      obtain ⟨R0, hR0, hd0⟩ := ihl R1 hR1
      exact ⟨R0, hR0, TowerComposition.dominates_trans hd hd0⟩

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
