import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartPointPullback
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureIdealProduct
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)

theorem normalizedBlowup_unitIdeal (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) {W : ModelSpace L.valuation L.FormField} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W (unitIdeal (vk := L.valuation))) :
    normalizedBlowup W unitIdeal = W := by
  have hX := hN.var hW hJ
  exact hV.eq_of_over hX.1 hW hX.2.1.1
    (fun R hR => ⟨R, (hN.of_princ hW hJ hR).2 ⟨1, (span_one R).symm⟩, dominates_self R⟩)

end
section
variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K}

theorem mem_levelModel_of_mem_goodLocus (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) (hok : IsAdmissibleLevel A L) {φs 𝔰 : IdealSheaf L.valuation L.FormField}
    (hm : DefinesLevelModel A L 𝔰) (hone : ∀ S ∈ goodLocus A L φs, (1 : L.FormField) ∈ 𝔰 S) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ goodLocus A L φs) : S ∈ levelModel A L 𝔰 :=
  (hN.of_princ hok.var hm.idl hS.1).2
    ⟨1, eq_span_one_of_one_mem_of_isOpenSubspace L hI (isOpenIn_self L hV hok.var) hm.idl hS.1 (hone S hS)⟩

theorem mem_goodLocus_of_one_mem_pullback (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) (hok : IsAdmissibleLevel A L)
    {φs 𝔰 : IdealSheaf L.valuation L.FormField} (hφ : IsCoherentIdealSheaf (L.formSpace A.variety) φs) (hm : DefinesLevelModel A L 𝔰) (hone : ∀ S ∈ goodLocus A L φs, (1 : L.FormField) ∈ 𝔰 S)
    {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ levelModel A L 𝔰) (h1 : (1 : L.FormField) ∈ pullback (L.formSpace A.variety) φs R) : R ∈ goodLocus A L φs := by
  have hX := hN.var hok.var hm.idl
  obtain ⟨S0, hS0, hdom⟩ := hX.2.1.1 R hR
  have hRl := isLocal_of_mem L hB hV hX.1 hR
  rw [hI.pull_at hok.var hS0 hRl hdom] at h1
  obtain ⟨hsub, hsp, -⟩ := hI.at_pt (isOpenIn_self L hV hok.var) hφ hS0
  have hS1 : (1 : L.FormField) ∈ φs S0 := by
    by_contra hn
    have hnu : φs S0 ⊆ nonunitsIn R := fun x hx => hdom.2 ⟨hsub hx, fun hu => hn (by
      have h' := mul_mem_span_of_mem hu.2.2 (subset_span (R := S0) hx)
      rw [hsp, inv_mul_cancel₀ hu.2.1] at h'
      exact h')⟩
    have h1n : (1 : L.FormField) ∈ nonunitsIn R := by
      rw [← hB.nonU_add hRl]
      exact span_mono hnu h1
    exact h1n.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hG : S0 ∈ goodLocus A L φs := ⟨hS0, hS1⟩
  have e : R = S0 :=
    hV.dom_eq hX.1 hR (mem_levelModel_of_mem_goodLocus hV hI hN hok hm hone hG) hRl (dominates_self R) hdom
  rw [e]
  exact hG

theorem definesLevelModel_unitIdeal (hO : GroundValuationHypotheses g) (hok : IsAdmissibleLevel A L) (hJ : IsCoherentIdealSheaf (L.formSpace A.variety) (unitIdeal (vk := L.valuation))) : DefinesLevelModel A L unitIdeal :=
  ⟨hJ, ⟨0, fun S _ => by rw [pow_zero]; exact S.one_mem⟩,
    fun S hS p hp => keepsAtForm_points_of_presentationAt hO.base hO.var hO.tor hO.keep hok hS hp⟩

theorem isStrictlyStable_levelModel_pullback (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) (hO : GroundValuationHypotheses g) (hK : LevelModelStrictStability g) (hok : IsAdmissibleLevel A L)
    (hJ1 : IsCoherentIdealSheaf (L.formSpace A.variety) (unitIdeal (vk := L.valuation))) {𝔰' J : IdealSheaf L.valuation L.FormField} (hm' : DefinesLevelModel A L 𝔰') (hJ : IsStrictlyStable A L (L.formSpace A.variety) J) :
    IsStrictlyStable A L (levelModel A L 𝔰') (pullback (L.formSpace A.variety) J) := by
  have e : levelModel A L unitIdeal = L.formSpace A.variety := normalizedBlowup_unitIdeal L hV hN hok.var hJ1
  have h := (hK A L unitIdeal hok (definesLevelModel_unitIdeal hO hok hJ1)).2.2.2.1 𝔰' J hm'
    (by rw [e]; exact (hN.var hok.var hm'.idl).2.1.1)
    (by rw [e]; exact hJ)
  rw [e] at h
  exact h

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
