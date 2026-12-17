import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BoundaryIdealPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GoodOpenLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.TaylorCoeffIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorCoefficientIdeals
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isHomogeneousIdeal_taylorCoeffIdeal (hT : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties vk) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk) {j : ℕ} {G : TorusGrading vk K j} {V : ModelSpace vk K}
    {π I : IdealSheaf vk K} (hV : G.IsCoveredByHomogeneousCharts V) (hπI : IsCoherentIdealSheaf V π) (hπinv : G.IsHomogeneousIdeal V π) (hIdl : IsCoherentIdealSheaf V (taylorCoeffIdeal π I))
    (hπ : ∀ R, π R ⊆ R) (hpt : ∀ R ∈ V, IsPoint R) (hmono : ∀ R ∈ V, IsMonomialIdeal π (taylorCoeffIdeal π I) R)
    {c : k} (hc : c ≠ 0) (hcπ : ∀ R ∈ V, algebraMap k K c ∈ radical R (π R)) :
    G.IsHomogeneousIdeal V (taylorCoeffIdeal π I) := by
  intro A₀ hA₀ hi₀ hAV₀
  obtain ⟨p, hp⟩ := hT.ex G (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.essFiniteType_of_isPoint (R := localizationAt A₀ ⊥) ⟨A₀, hA₀, ⊥, Ideal.isPrime_bot, rfl⟩)
  refine (hT.invIdl_iff hp hV hIdl).2 (fun R hR => ?_) A₀ hA₀ hi₀ hAV₀
  have hkR := hT.keeps_sp hp hV R hR
  have key := hK.kspan p.τ hkR (S := taylorCoeffIdeal π I R ∩ monomials π R) (T := taylorCoeffIdeal π I R ∩ monomials π R) (fun m hm d => by
    obtain ⟨u, hu, -, hτ⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit.scalesByUnit_of_subset_radical hK p.τ p.id0 p.lev (hpt R hR) hkR hm.2.1 hc (hcπ R hR) hm.2.2.2
    rw [hτ, MvPowerSeries.coeff_C_mul]
    have e : m * coeff d u = (⟨coeff d u, hu d⟩ : R) • m := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span hm))
  intro f hf
  have e := hmono R hR
  rw [e] at hf ⊢
  exact key f hf

end

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorCoefficientIdeals in
theorem logDerivativeClosureMonomial (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk)
    (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) (hN2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty vk) (hMo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk) (hGC : LogChartNearGoodPoint vk)
    (hCG : PointsOfLogChartGood vk) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique vk) (hTP : TaylorMapExistsUnique vk) (hML : TaylorStableIdealEqSpanTerms vk) (hTermMemMonomialsIff : TermMemMonomialsAndNonUnitIff vk)
    (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hTC : TaylorMapsDifferByReparam vk) (hChartPointTaylorReparam : LogBlowupChartPointTaylorReparam vk) (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk)
    (hT : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties vk) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk)
    (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hTL : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk) (hCF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hMS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogDerivativeClosureMonomial vk := by
  intro K _ _ j F W V I hMod hVo hVinv hgood hI
  obtain ⟨hWvar, -, -, hπQ, -, -⟩ := hMo.var hMod
  obtain ⟨J0, -, hWe⟩ := hMod
  have hVW : V ⊆ W := hVo.1
  have hVo' := hVo.2
  have hpt : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVo' R hR; exact ⟨A, hA, hRA⟩
  have hπsub : ∀ R, pullback F.X F.π R ⊆ R := pullback_boundaryIdeal_subset F
  have hH : ∀ R ∈ V, HasTaylorMap (pullback F.X F.π) R := fun R hR => hasTaylorMap_of_hasLogCoordinates hTP (hpt R hR) (hgood R hR)
  have hπV : IsCoherentIdealSheaf V (pullback F.X F.π) := fun A hA hAV => hπQ.1 A hA (hAV.trans hVW)
  have hπinv : F.G.IsHomogeneousIdeal V (pullback F.X F.π) := fun A hA hi hAV => hπQ.2.1 A hA hi (hAV.trans hVW)
  have hIdl := isCoherentIdealSheaf_taylorCoeffIdeal hB hG2 hV hSA hPowerSeriesExtensionProperties hTP hTC hGC hCG hLogChartTaylorExistsUnique hTL hCF hMS hpt hπsub hgood hI.1 hπV
  have hIsub : ∀ R ∈ V, I R ⊆ R := fun R hR => by
    obtain ⟨A, hA, hRA, hAV⟩ := hVo' R hR
    obtain ⟨S, -, hSA', -, hS⟩ := hI.1 A hA hAV
    rw [hS R hRA]
    exact span_subset_of_subset fun x hx => (hB.spec_iff.1 hRA).2.1 (hSA' hx)
  have hInv := isHomogeneousIdeal_taylorCoeffIdeal hT hK hVinv hπV hπinv hIdl hπsub hpt
    (fun R hR => isMonomialIdeal_taylorCoeffIdeal hSA hTP hML hTermMemMonomialsIff (hpt R hR) (hπsub R) (hIsub R hR) (hH R hR))
    (Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.GoodOpenLocus.boundaryConstant_ne_zero F) (fun R hR => by
      have hRW := hVW hR
      rw [hWe] at hRW
      obtain ⟨R0, h0, -, -, -, -, -, -, d0⟩ := hRW
      refine ⟨Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.GoodOpenLocus.algebraMap_boundaryConstant_mem F R, 1, Submodule.subset_span ?_⟩
      rw [pow_one, Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.GoodOpenLocus.pullback_eq_span_boundaryConstant F h0 d0]
      exact Submodule.subset_span rfl)
  have hpull : ∀ R S, R ∈ V → IsLocalSubalgebra S → Dominates S R →
      pullback F.X F.π S = span S (pullback F.X F.π R) := by
    intro R S hRV hSl hd
    have hRW := hVW hRV
    rw [hWe] at hRW
    obtain ⟨R0, h0, -, -, -, -, -, -, d0⟩ := hRW
    have hRl : IsLocalSubalgebra R := (hB.pt (hpt R hRV)).1
    rw [pullback_eq_span_of_dominates hB F.var subset_rfl h0 hSl (dominates_trans hd d0),
      pullback_eq_span_of_dominates hB F.var subset_rfl h0 hRl d0, span_span_of_le hd.1]
  refine ⟨taylorCoeffIdeal (pullback F.X F.π) I, ⟨hIdl, hInv, fun R hR => (hI.2.2 R hR).trans (radical_mono (subset_taylorCoeffIdeal hSA (hH R hR)))⟩,
    fun R hR => ⟨isLogDerivativeClosure_taylorCoeffIdeal (hH R hR), isMonomialIdeal_taylorCoeffIdeal hSA hTP hML hTermMemMonomialsIff (hpt R hR) (hπsub R) (hIsub R hR) (hH R hR)⟩, ?_⟩
  rintro V' ⟨m, hm, hmono, rfl⟩ S hS
  exact hasLogCoordinates_and_isLogDerivativeClosure_normalizedBlowup hB hN hSA hPowerSeriesExtensionProperties hTP hMonomialEqUnitMulTerm hChartPointTaylorReparam hWvar hVW hVo' hH hπsub hpull hm hmono hS

end Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.TaylorCoeffIdeal
