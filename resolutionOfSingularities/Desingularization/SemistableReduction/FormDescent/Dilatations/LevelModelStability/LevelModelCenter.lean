import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ExtendedIdeal
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ExtendedIdealStability
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped BigOperators NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

theorem levelModelCenterExistsUnique_of_properties [IsAlgClosed kk] (g : RankOneBase kk) (hSp : ExistsFormModelOfDefinedOverForm.{u}) (hExistsIdealOfForm : ExistsIdealOfIdealForm.{u}) (hNO : NormalizedBlowupDominatesForm.{u}) (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE)
    (hCoeffPreservation : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIcS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE) (hNS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hVL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hNL : NormalizedBlowupAtEveryLevel g) : BlowupDominatesLevelModelWithUniqueCenters g := by
  intro A L 𝔰 hL hs
  obtain ⟨hst, s, J, hsX, hJ, hD, hJe⟩ := isStableIdeal_extendedIdeal hSp hExistsIdealOfForm hTS hCoeffPreservation hBS hVS hIcS hL hs
  have hnb : normalizedBlowup A.variety J = normalizedBlowup A.variety (extendedIdeal L 𝔰) := hNS.congr hJe
  have h𝔰 : IsCoherentIdealSheaf s.𝒳 𝔰 := by
    rw [hsX]
    exact hs.idl
  have hover : ∀ R ∈ normalizedBlowup A.variety (extendedIdeal L 𝔰), ∃ S ∈ levelModel A L 𝔰, Dominates (L.restrictSubalgebra R) S := by
    intro R hR
    have h := (hNO kk g A.K L A.variety s J 𝔰 A.F.var hJ h𝔰 hD).1 R (by rw [hnb]; exact hR)
    rw [hsX] at h
    exact h
  refine ⟨hst, hover, fun z hz => ?_⟩
  obtain ⟨R, ⟨hR, hcR⟩, huR⟩ :=
    hM.centre (⟨extendedIdeal L 𝔰, hst.1, rfl⟩ : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety (extendedIdeal L 𝔰))) hz.1
  obtain ⟨S, hS, hd⟩ := hover R hR
  have hcS : IsCenterInFunctionFieldForm L z S := isCenterAtLevel_of_dominates (isCenterAtLevel_restrictSubalgebra_of_hasCenter hcR) hd
  have hW : IsSeparatedVariety (levelModel A L 𝔰) := ((hNL L).var hL.var hs.idl).1
  refine ⟨S, hS, hcS, isInClosedFiber_of_mem_normalizedTube A.F hz hcS,
    fun S' hS' hc' => eq_of_isCenterAtLevel (hVL L.toDiscreteSubfieldOver) hW hS hS' hcS hc',
    fun R' hR' hc' => ?_⟩
  rw [huR R' ⟨hR', hc'⟩]
  exact hd

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
