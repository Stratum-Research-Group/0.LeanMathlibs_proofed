import Desingularization.WeakFactorization.WallCrossing.Zigzags.PermissiblePullbacks
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing.Zigzags
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans Desingularization.WeakFactorization.MonomialFans.ModelComposition Desingularization.WeakFactorization.WallCrossing

universe u

variable (k : Type u) [Field k]

theorem exists_side_toric_zigzag [Desingularization.PerfectBaseField k] (hSub : PermissibleCenterOfSubDivisor.{u} k) (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K)
    (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (W : _root_.Desingularization.LogRegularModels.Model k K)
    (D J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D)
    (hG : ∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular D R) (hWM : IsModel Y I W) (hWD : ∀ R ∈ W, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R)
    (hBT : BarycentricTowerExists.{u} k) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (hJo : ∀ R ∈ W, (1 : K) ∈ D R → (1 : K) ∈ J R)
    (hreg : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W J)) (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback W D) R)
    (htor : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J, ∀ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R → ToricChartOver k D R R')
    (hD₂ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂) (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) (hOff : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem W D (_root_.Desingularization.LogRegularModels.pullback Y D₂)) :
    ∃ (M B : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ) (ξ : Fin m → Subalgebra k K), _root_.Desingularization.LogRegularModels.IsCoherentIdeal W M ∧ (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D M R) ∧
      ZigzagWithBoundary Y I D₂ (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) ∧ SncSimplicial (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) B ξ ∧ IsModel Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W M, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ B R) ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W M, B R = _root_.Desingularization.LogRegularModels.pullback W D R) ∧
      (∀ R, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → (∃ R₀ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W M, _root_.Desingularization.LogRegularModels.Dominates R R₀) → _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) B R = _root_.Desingularization.LogRegularModels.pullback W D R) ∧
      Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) B (_root_.Desingularization.LogRegularModels.pullback Y D₂) := by
  have hBs := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hVr := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hIs := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have F := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.birational_algebra_facts k
  obtain ⟨Mp, hMp, hMpm, hMpe⟩ := monomial_at_points k K W D J hW hD hG hJ hJo hreg htor
  rw [← hMpe] at hreg hsnc ⊢
  obtain ⟨hXv, hXD, -⟩ := monomial_good k K W D Mp hW hD hG hMp hMpm
  have hWY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver W Y := by obtain ⟨J₀, -, -, e⟩ := hWM; rw [e]; exact normalizedBlowup_over
  have hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) Y := over_trans normalizedBlowup_over hWY
  have hXM : IsModel Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) := by
    rw [hMpe]; exact model_composition k K Y I W J hY hI hWM hJ (fun R hR h1 => hJo R hR (hWD R hR h1))
  have hXD1 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Mp, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W D R :=
    one_mem_pullback_transfer hBs hVr hIs hY hI hWY normalizedBlowup_over hXv hWD
  have hOffX : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) (_root_.Desingularization.LogRegularModels.pullback W D) (_root_.Desingularization.LogRegularModels.pullback Y D₂) := transverse_pull hY hW hD hWY hXv normalizedBlowup_over hOff
  obtain ⟨n, Xs, Cs, h0, hst, hall, m, ξ, hss⟩ := hBT K (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) (_root_.Desingularization.LogRegularModels.pullback W D) hXv hXD hreg hsnc
  have hov : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Xs i) (Xs 0) := tower_over_base Xs Cs (fun i => (hst i).2.2)
  have hovX' : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Xs i) (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) := fun i => by have := hov i; rwa [h0] at this
  have hOffs : ∀ i, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (Xs i) (_root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) (_root_.Desingularization.LogRegularModels.pullback W D)) (_root_.Desingularization.LogRegularModels.pullback Y D₂) := fun i =>
    transverse_pull hY hXv hXD hXY (hall i).1 (hovX' i) hOffX
  have hpp : ∀ R, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → (∃ R₀ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Mp, _root_.Desingularization.LogRegularModels.Dominates R R₀) →
      _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) (_root_.Desingularization.LogRegularModels.pullback W D) R = _root_.Desingularization.LogRegularModels.pullback W D R :=
    fun R hl hd => hIs.pull_pull hW hXv normalizedBlowup_over hl hd
  have hovX : ∀ i, ∀ R ∈ Xs i, ∃ R₀ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Mp, _root_.Desingularization.LogRegularModels.Dominates R R₀ := fun i => hovX' i
  have hZ : ZigzagWithBoundary Y I D₂ (Xs (Fin.last n)) (Xs 0) :=
    zigzag_of_blowup_tower k Y I D₂ (_root_.Desingularization.LogRegularModels.pullback W D) n Xs Cs hY hI (by rw [h0]; exact hXM)
      (fun i => ⟨(hall i).1, (hall i).2.2.1⟩) (by rw [h0]; exact hXD1)
      (fun i => ⟨permissible_pull_of_permissible hSub hY (hall _).1 (over_trans (hovX' _) hXY) (hall _).2.1 (hall _).2.2.2 hD₂ hpr
          (hOffs _) (permissible_of_coordinate_center (hst i).1 (hst i).2.1),
        fun R hR h1 => one_mem_of_coordinateCentre F (hall _).1 (hall _).2.1 (hst i).1 hR
          (by rw [h0] at h1; exact h1), (hst i).2.2⟩)
  have hconv : ∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback W D) Mp R := by
    intro R hR
    have := hMpm R hR
    unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at this ⊢
    rwa [monomials_pullback_eq hIs hW hD hR]
  obtain ⟨Mb, hMb, hMbm, hMbe⟩ := tower_composition k K W D (n + 1)
    (Fin.cons W Xs : Fin (n + 1 + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Fin.cons Mp Cs : Fin (n + 1) → _root_.Desingularization.LogRegularModels.IdealSheaf k K) hW hD hG rfl (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
        exact ⟨hMp, hconv, h0.trans rfl⟩
      · simp only [← Fin.succ_castSucc, Fin.cons_succ]
        refine ⟨(hst j).2.1.1, fun R hR => ?_, (hst j).2.2⟩
        have := isMonomialIdeal_of_coordinateCentre F (hall _).1 (hall _).2.1 (hst j).1 hR
        unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at this ⊢
        rwa [Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.monomials_congr (hpp R (isLocal_of_mem_variety hBs hVr (hall _).1 hR) (hovX _ R hR))] at this)
  have hXb : Xs (Fin.last n) = _root_.Desingularization.LogRegularModels.normalizedBlowup W Mb := by
    have := hMbe
    rw [← Fin.succ_last, Fin.cons_succ] at this
    exact this
  have hVb : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mb) := hXb ▸ (hall _).1
  have hOv : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mb) (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) := by rw [← hXb, ← h0]; exact hov _
  have hMb' : IsModel Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mb) := by
    rw [← hXb]; exact isModel_of_zigzag (zigzag_symm hZ) (by rw [h0]; exact hXM)
  refine ⟨Mb, _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup W Mp) (_root_.Desingularization.LogRegularModels.pullback W D), m, ξ, hMb, hMbm, ?_, hXb ▸ hss, hMb', ?_, ?_, ?_, ?_⟩
  · rw [← hXb, ← h0]; exact hZ
  · exact one_mem_pullback_transfer hBs hVr hIs hY hI hXY hOv hVb hXD1
  · intro R hR
    exact hpp R (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isLocalSubalgebra_of_mem_normalizedBlowup hBs hR) (hOv R hR)
  · intro R hl ⟨R₀, hR₀, hd⟩
    rw [hIs.pull_pull hXv hVb hOv hl ⟨R₀, hR₀, hd⟩]
    obtain ⟨R₁, hR₁, hd₁⟩ := hOv R₀ hR₀
    exact hpp R hl ⟨R₁, hR₁, dominates_trans hd hd₁⟩
  · rw [← hXb]; exact hOffs _

end Desingularization.WeakFactorization.WallCrossing.Zigzags
