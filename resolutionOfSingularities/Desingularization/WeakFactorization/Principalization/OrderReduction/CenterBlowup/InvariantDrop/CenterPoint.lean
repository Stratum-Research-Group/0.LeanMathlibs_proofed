import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.CenterConditions
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.BoundaryCasts
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.PointsAndSubspaces
import Desingularization.SemistableReduction.LogChartAlgebra.VarietyCharts
import Desingularization.WeakFactorization.LogChartChanges.PermissibleBlowupSnc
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem residualDegree_castBoundary {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (P : LogMonomialPresentation π II R) :
    residualDegree (LogMonomialPresentation.castBoundary h P) = residualDegree P := by
  unfold residualDegree
  rw [residualExponents_castBoundary]
  rfl

theorem invariant_congr_boundary {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) :
    residualOrder π II R = residualOrder π' II R := by
  unfold residualOrder
  congr 1
  ext d
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨LogMonomialPresentation.castBoundary h P, (residualDegree_castBoundary h P).symm⟩
  · rintro ⟨P, rfl⟩
    exact ⟨LogMonomialPresentation.castBoundary h.symm P, (residualDegree_castBoundary h.symm P).symm⟩

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem stalk_eq_spanIn_of_le {X : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {z R' : Subalgebra k K}
    (hz : z ∈ X) (hR' : R' ∈ X) (hle : z ≤ R') : J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J z) := by
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨⟨s, -, -, hs, hXeq⟩, -⟩ := id hX
  have hzU : z ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXeq ▸ hz
  simp only [Set.mem_iUnion] at hzU
  obtain ⟨A, hA, hzA⟩ := hzU
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXeq]
    intro R hR
    simp only [Set.mem_iUnion]
    exact ⟨A, hA, hR⟩
  obtain ⟨S, -, -, -, hS⟩ := hJ A (hs A hA) hAX
  have hAz : A ≤ z := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.le_of_mem_spec hSP hzA
  have hR'A : R' ∈ _root_.Desingularization.LogRegularModels.spec A :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.mem_spec_of_le_of_mem_variety
      hSP hX hAX hR' (hAz.trans hle)
  rw [hS R' hR'A, hS z hzA]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_mono Submodule.subset_span
  · rw [Submodule.span_le]
    intro x hx
    exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.mem_spanIn_of_le hle hx

theorem mem_genericPoints_off_center {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C)
    (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) {z : Subalgebra k K}
    (hz' : z ∈ nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀) (hzX : z ∈ X) (h1 : (1 : K) ∈ C z) :
    z ∈ nonMonomialLocusGenericPoints X π II ρ₀ ∧ residualOrder (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) z = residualOrder π II z := by
  obtain ⟨-, hzN, hzmax⟩ := hz'
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hNBCD : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hCcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X C := hC.1.1
  refine ⟨⟨hzX, (inNonMonomialLocus_blowup_away_iff hX hC hII hzX h1).1 hzN, ?_⟩, ?_⟩
  · intro R hRX hRN hle
    have h1R : (1 : K) ∈ C R := by
      rw [stalk_eq_spanIn_of_le hX.is_variety hCcoh hzX hRX hle]
      exact Submodule.subset_span h1
    have hRY : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C :=
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem
        hNBCD hX.is_variety hCcoh hRX h1R
    exact hzmax R hRY ((inNonMonomialLocus_blowup_away_iff hX hC hII hRX h1R).2 hRN) hle
  · exact (residualOrder_congr (ideal_pullback_self hX hII hzX)).trans
      (invariant_congr_boundary (boundary_pullback_away_from_center hX hC hzX h1))

noncomputable def centerPoint (X : _root_.Desingularization.LogRegularModels.Model k K) (z : Subalgebra k K) : Subalgebra k K := by
  classical exact if h : ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates z R then h.choose else z

theorem centerPoint_spec {X : _root_.Desingularization.LogRegularModels.Model k K} {C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} (h : z ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) :
    centerPoint X z ∈ X ∧ _root_.Desingularization.LogRegularModels.Dominates z (centerPoint X z) := by
  have hex : ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates z R := by
    obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := h
    exact ⟨R, hRX, hdom⟩
  have key : centerPoint X z = hex.choose := by
    unfold centerPoint
    split
    · rfl
    · contradiction
  rw [key]
  exact hex.choose_spec

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
