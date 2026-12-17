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
namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans Desingularization.WeakFactorization.StarSubdivision Desingularization.WeakFactorization.MonomialFans.ModelComposition Desingularization.WeakFactorization.Toric.MonomialIdeals
  Desingularization.WeakFactorization.WallCrossing.Zigzags

universe u

variable (k : Type u) [Field k]

theorem toric_link_of_star_step [Desingularization.PerfectBaseField k] (hT : StarSubdivisionPermissibleStep.{u} k) (hSub : PermissibleCenterOfSubDivisor.{u} k) : ToricZigzagWithBoundary.{u} k := by
  intro hTWF K _ _ Y I D₂ X D m ξ KK hY hI hsnc hmod hbd hKK hmon hreg hnc hD₂ hpr hone
  have hBA := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.birational_algebra_facts k
  have hSP :=
    Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts.subalgebra_spectrum hBA
  have hNV :=
    Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts.normal_variety hBA
  have hCI :=
    Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts.coherent_ideals hBA
  have hXn : LogRegularModels.IsNormalVariety X := hsnc.is_variety
  have hXD : LogRegularModels.IsCoherentIdeal X D := hsnc.is_ideal
  have hRTM := Desingularization.WeakFactorization.ToroidalFans.toric_model_realization k
  obtain ⟨Δ₀, hfan⟩ := Desingularization.WeakFactorization.ToroidalFans.exists_fan_of_snc k K X D m ξ hsnc
  obtain ⟨Δ', hRef', hProj', hEq'⟩ :=
    Desingularization.WeakFactorization.ToroidalFans.normalizedBlowup_isFan k K X D m ξ Δ₀ KK hsnc hfan hKK hmon
      hreg hnc
  obtain ⟨l, F, h0, hl, hF, hstep⟩ := hTWF m Δ₀ Δ' hRef' hProj'
  have hXY : LiesOver X Y := by
    obtain ⟨J, -, -, rfl⟩ := hmod
    exact Desingularization.WeakFactorization.MonomialFans.ModelComposition.normalizedBlowup_over
  
  have key : ∀ Δ : RegularFan m, Δ.IsRefinement Δ₀ → Δ.IsProjectiveOver Δ₀ →
      LogRegularModels.IsNormalVariety (toricModel X D ξ Δ) ∧ IsRegularSpace (toricModel X D ξ Δ) ∧
      LogRegularModels.IsCoherentIdeal (toricModel X D ξ Δ) (LogRegularModels.pullback X D) ∧
      (∀ R ∈ toricModel X D ξ Δ,
        LogRegularModels.IsRegularWithNormalCrossings (LogRegularModels.pullback X D) R) ∧
      LiesOver (toricModel X D ξ Δ) X ∧ IsModel Y I (toricModel X D ξ Δ) := by
    intro Δ hR hP
    have hadm :=
      Desingularization.WeakFactorization.StarSubdivision.admissibleModel_toricModel hRTM hsnc hfan hR hP
    obtain ⟨KK', hKK', hmon', hEq, -⟩ := hRTM K X D m ξ Δ₀ Δ hsnc hfan hR hP
    refine ⟨hadm.isVariety, hadm.reg, hadm.isIdeal_pullback, ?_, ?_, ?_⟩
    · intro R hR'
      obtain ⟨R₀, σ, hW⟩ := Desingularization.WeakFactorization.StarSubdivision.mem_toricModel_iff.mp hR'
      obtain ⟨x, h1, h2, h3, h4⟩ :=
        Desingularization.WeakFactorization.ToroidalFans.coordinates_at_points k K X D m ξ hsnc R₀ hW.mem
      exact Desingularization.WeakFactorization.StarSubdivision.snc_at_chart
        (Desingularization.WeakFactorization.ToroidalFans.fan_model_dictionary k) hsnc hfan hR hP hadm hW
        ⟨h1, h2, h3, h4⟩
    · rw [hEq]
      exact Desingularization.WeakFactorization.MonomialFans.ModelComposition.normalizedBlowup_over
    · rw [hEq]
      refine Desingularization.WeakFactorization.ToroidalFans.model_composition k K Y I X KK' hY hI hmod hKK' ?_
      intro R hRX h1
      exact Desingularization.WeakFactorization.Toric.MonomialIdeals.one_mem_of_monomial_ideal hCI hNV hXn hKK'
        hRX (hmon' R hRX) (hbd R hRX h1)
  
  have gen : ∀ (A B : RegularFan m) (τ : Finset (Fin m → ℤ)), A.IsRefinement Δ₀ → A.IsProjectiveOver Δ₀ →
      B.IsRefinement Δ₀ → B.IsProjectiveOver Δ₀ → B.IsStarSubdivision A τ →
      ∃ C, IsPermissibleCenter (toricModel X D ξ A) (LogRegularModels.pullback Y D₂) C ∧
        LogResolution.RegularSystemMonomials.OneMemOfOneMem (toricModel X D ξ A)
          (LogRegularModels.pullback Y I) C ∧
        toricModel X D ξ B = LogRegularModels.normalizedBlowup (toricModel X D ξ A) C := by
    intro A B τ hRA hPA hRB hPB hst
    obtain ⟨hnA, -, hcA, hsA, hoA, -⟩ := key A hRA hPA
    obtain ⟨C, hperm, h1C, hEqB⟩ := hT K X D m ξ Δ₀ A B τ hsnc hfan hRA hPA hRB hPB hst
    refine ⟨C, ?_, ?_, hEqB⟩
    · exact Desingularization.WeakFactorization.WallCrossing.Zigzags.permissible_pull_of_permissible hSub hY hnA
        (Desingularization.WeakFactorization.MonomialFans.ModelComposition.over_trans hoA hXY) hcA hsA hD₂ hpr
        (Desingularization.WeakFactorization.WallCrossing.Zigzags.transverse_pull hY hXn hXD hXY hnA hoA hone) hperm
    · intro R hR h1
      exact h1C R hR
        (Desingularization.WeakFactorization.MonomialFans.ModelComposition.one_mem_pullback_transfer hSP hNV hCI
          hY hI hXY hoA hnA hbd R hR h1)
  have stepZ : ∀ i : Fin l,
      ZigzagWithBoundary Y I D₂ (toricModel X D ξ (F i.castSucc)) (toricModel X D ξ (F i.succ)) := by
    intro i
    obtain ⟨-, hr1, -, -, -, hm1⟩ := key _ (hF i.castSucc).1 (hF i.castSucc).2
    obtain ⟨-, hr2, -, -, -, hm2⟩ := key _ (hF i.succ).1 (hF i.succ).2
    obtain ⟨τ, h | h⟩ := hstep i
    · obtain ⟨C, hp, ho, he⟩ := gen _ _ τ (hF _).1 (hF _).2 (hF _).1 (hF _).2 h
      exact Relation.ReflTransGen.single ⟨hm1, hm2, hr1, hr2, Or.inl ⟨C, hp, ho, he⟩⟩
    · obtain ⟨C, hp, ho, he⟩ := gen _ _ τ (hF _).1 (hF _).2 (hF _).1 (hF _).2 h
      exact Relation.ReflTransGen.single ⟨hm1, hm2, hr1, hr2, Or.inr ⟨C, hp, ho, he⟩⟩
  have chain : ∀ (j : ℕ) (hj : j < l + 1),
      ZigzagWithBoundary Y I D₂ (toricModel X D ξ (F 0)) (toricModel X D ξ (F ⟨j, hj⟩)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [Fin.zero_eta]
      exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (stepZ ⟨j, by omega⟩)
  have hfin := chain l (by omega)
  have e0 : toricModel X D ξ (F 0) = LogRegularModels.normalizedBlowup X KK :=
    (Desingularization.WeakFactorization.ToroidalFans.toricModel_congr X D ξ h0).trans hEq'.symm
  have eL : toricModel X D ξ (F ⟨l, by omega⟩) = X :=
    (Desingularization.WeakFactorization.ToroidalFans.toricModel_congr X D ξ hl).trans
      (Desingularization.WeakFactorization.ToroidalFans.toricModel_of_own_fan k K X D m ξ Δ₀ hsnc hfan)
  rw [e0, eL] at hfin
  exact hfin

end Desingularization.WeakFactorization.WallCrossing
