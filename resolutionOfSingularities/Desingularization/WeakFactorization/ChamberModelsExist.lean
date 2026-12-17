import Desingularization.WeakFactorization.ChamberResolution.WallCondition
import Desingularization.WeakFactorization.ChamberResolution.BlowupAwayFromDivisor
import Desingularization.WeakFactorization.ChamberResolution.DegreeOneUnits
import Desingularization.WeakFactorization.MonomialMembershipCriterion
import Desingularization.WeakFactorization.ToricPointMonoids.FacesAndMonomials
import Desingularization.WeakFactorization.PrincipalRadicalOfSnc
import Desingularization.WeakFactorization.WallDivisorIdeal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.ChamberResolution Desingularization.WeakFactorization.WeightedModels

universe u

theorem chamberModels_exist : ChamberModelFromCharts.{u} := by
  intro hCE hT hTN hTF hG hCC k K L _ _ _ _ _ _ F C hC
  obtain ⟨Y, I, Wd, hadj⟩ := hC
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  have hDw : WallDivisorIdealIsIdeal.{u} := wall_divisor_ideal_is_ideal
  have hMT : MonomialsAreToric.{u} := exists_face_monomial_of_monomial
  have hMM : ToricPointMonomialMemIff.{u} := toricPoint_monomial_mem_iff
  obtain ⟨V, m, hres⟩ := exists_isResolution hDw hCE hT hG hCC hadj
  have hCM := isVariety_chamberModel hCE hCC hadj
  have hgood := goodSet_chamberModel hDw hCE hT hG hCC hadj
  have hblow := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hCM.1 hres.is_ideal
  rw [← hres.eq_blowup] at hblow
  have hV : LogRegularModels.IsNormalVariety V := hblow.1
  have hSS := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hGP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hCI := isIdeal_chamberIdeal hDw hCE hCC hadj
  have hVC : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver V C.space := by
    intro R hR
    obtain ⟨R1, hR1, hd1⟩ := hblow.2.1.1 R hR
    obtain ⟨R0, hR0, hd0⟩ := hCM.2 R1 hR1
    exact ⟨R0, hR0, dominates_trans hd1 hd0⟩
  have hP := (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isIdealSheaf_pull_of_liesOver
    hSS hGP hNV hgood.1 (isOpenIn_self hV) hVC hCI).1
  have hsub : ∀ R ∈ V, LogRegularModels.pullback C.space (chamberIdeal F C) R ⊆ (R : Set K) := by
    intro R hR
    obtain ⟨A, hA, hRA, hAV⟩ := hNV.pt hV hR
    obtain ⟨S0, -, hS0A, -, hS0⟩ := hP A hA hAV
    have hS0R : S0 ⊆ (R : Set K) := fun y hy => Localizations.le_of_mem_spec hRA (hS0A hy)
    rw [hS0 R hRA]
    exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_of_subset hS0R
  have hrad : ∀ R ∈ V, LogRegularModels.radical R (LogRegularModels.pullback C.space (chamberIdeal F C) R) =
      LogRegularModels.radical R (chamberDivisorIdeal F C R) := fun R hR => (radical_radical (hsub R hR)).symm
  refine ⟨V, chamberDivisorIdeal F C, hV, ?_, ?_, ?_, resolution_isBlowup_away_from_divisor hDw hCE hCC F C Y I Wd hadj V m hres,
    resolution_trivial_of_degree_one_unit hDw hCE hCC F C Y I Wd hadj V m hres,
    exists_toricPoint_wall_condition hT hTN hTF hMT hMM hDw hCE hCC hres⟩
  · intro A hA hAV
    obtain ⟨S0, -, hS0A, hS0ne, hS0⟩ := hP A hA hAV
    obtain ⟨S, hSf, hSA, hSne, hS⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.exists_finite_generators_rad hSS hA hS0A hS0ne
    refine ⟨S, hSf, hSA, hSne, fun R hR => ?_⟩
    show LogRegularModels.radical R (LogRegularModels.pullback C.space (chamberIdeal F C) R) = _
    rw [hS0 R hR, hS R hR]
  · intro R hR
    exact snc_congr_radical (hres.snc R hR) (hrad R hR)
  · intro R hR
    exact principal_radical_of_snc _ R
      (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isPoint_of_isNormalVariety hV hR)
      (hres.snc R hR)

end Desingularization.WeakFactorization
