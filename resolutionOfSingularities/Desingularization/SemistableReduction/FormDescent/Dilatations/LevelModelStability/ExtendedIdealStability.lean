import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ExtendedIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointValuationSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableIdealPresentations
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
open scoped BigOperators NNReal
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem mapsCoeffsInto_extendedIdeal (hCoeffPreservationProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {𝔰 : IdealSheaf L.valuation L.FormField}
    {R : Subalgebra g.vE.integer K} {p : LocalPresentation g.vE K} (hkR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (R : Set K)) (hk : PresentationPreserves L p (𝔰 (L.restrictSubalgebra R))) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (extendedIdeal L 𝔰 R) := by
  refine hCoeffPreservationProperties.kspan p.τ (S := L.incl '' 𝔰 (L.restrictSubalgebra R)) (T := L.incl '' 𝔰 (L.restrictSubalgebra R)) hkR (fun f hf d => ?_)
  obtain ⟨y, hy, rfl⟩ := hf
  obtain ⟨c, hc, e⟩ := hk y hy d
  rw [← e]
  exact Submodule.subset_span ⟨c, hc, rfl⟩

theorem isStableIdeal_extendedIdeal [IsAlgClosed kk] (hSp : ExistsFormModelOfDefinedOverForm.{u}) (hExistsIdealOfIdealForm : ExistsIdealOfIdealForm.{u}) (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) (hCoeffPreservationProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE)
    (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hIcS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE)
    {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : IdealSheaf L.valuation L.FormField} (hL : IsAdmissibleLevel A L) (hs : DefinesLevelModel A L 𝔰) :
    A.IsStableIdeal (extendedIdeal L 𝔰) ∧ ∃ (s : FormModel L A.variety) (J : IdealSheaf g.vE A.K), s.𝒳 = L.formSpace A.variety ∧ IsCoherentIdealSheaf A.variety J ∧ IsIdealForm s J 𝔰 ∧
      ∀ R ∈ A.variety, J R = extendedIdeal L 𝔰 R := by
  obtain ⟨s⟩ := hSp kk g g.E₀ A.K A.variety L A.F.var hL.cov
  have hsX := spread_eq_formSpace s
  have h𝔰 : IsCoherentIdealSheaf s.𝒳 𝔰 := by rw [hsX]; exact hs.idl
  have hc𝔰 : IsCosupportedIn s.𝒳 𝔰 L.uniformizerIdeal := by rw [hsX]; exact isCosupportedIn_uniformizerIdeal hs.pow
  obtain ⟨J, hJ, hcJ, hD, hJe⟩ := hExistsIdealOfIdealForm kk g A.K L A.variety s 𝔰 A.F.var h𝔰 hc𝔰
  have hJe' : ∀ R ∈ A.variety, J R = extendedIdeal L 𝔰 R := hJe
  have hIdl : IsCoherentIdealSheaf A.variety (extendedIdeal L 𝔰) := isCoherentIdealSheaf_congr hJe' hJ
  have hcos : IsCosupportedIn A.variety (extendedIdeal L 𝔰) (groundConstantIdealOnBase g A.K) := fun R hR => (hJe' R hR) ▸ hcJ R hR
  have htor : ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto A.c.tor.τ (extendedIdeal L 𝔰 R) := fun R hR =>
    _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_extendedIdeal hCoeffPreservationProperties (hTS.keeps_sp A.c.isTor A.F.inv R hR) (hs.sst (L.restrictSubalgebra R) ⟨R, hR, rfl⟩ A.c.tor (Or.inl rfl))
  refine ⟨⟨⟨hIdl, (hTS.invIdl_iff A.c.isTor A.F.inv hIdl).2 htor, fun R hR _ hx => hcos R hR (pullback_boundaryIdeal_subset_span_uniformizer A hx)⟩, ?_⟩,
    s, J, hsX, hJ, hD, hJe'⟩
  intro m hm R hR p hp f hf d
  have hkR := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.mapsCoeffsInto_of_mem_presentationsAt hBS hVS hCoeffPreservationProperties A.F.var m hR hp
  obtain ⟨i, rfl, hRs⟩ := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.exists_eq_presentation_of_mem_presentationsAt hBS hVS A.F.var m hR hp
  have hAR : m.A i ≤ R := (hBS.spec_iff.1 hRs).2.1
  have hat : IsPresentationAt A L (L.restrictSubalgebra R) (m.p i) := Or.inr ⟨m, hm, i, rfl, fun x hx => hAR hx⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.mem_integralClosure_of_mem hIcS (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mapsCoeffsInto_extendedIdeal hCoeffPreservationProperties hkR (hs.sst (L.restrictSubalgebra R) ⟨R, hR, rfl⟩ _ hat) f hf d)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
