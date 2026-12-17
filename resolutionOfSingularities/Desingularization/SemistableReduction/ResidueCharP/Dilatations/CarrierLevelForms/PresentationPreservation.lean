import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelPresentation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K]

theorem presentationPreserves_iff_mapsCoeffsInto (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : IsPresentationOverForm L p) (I : Set L.FormField) :
    PresentationPreserves L p I ↔ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto (levelMove L p hp) I := by
  have e : ∀ f d, L.incl (coeff d (levelMove L p hp f)) = coeff d (p.τ (L.incl f)) := fun f d => by
    rw [← map_inclusion_levelMove L p hp f, coeff_map]
  constructor
  · intro h f hf d
    obtain ⟨c, hc, hcd⟩ := h f hf d
    rw [← e] at hcd
    rw [← L.incl.injective hcd]
    exact hc
  · intro h f hf d
    exact ⟨_, h f hf d, e f d⟩

theorem isMoveOverForm_of_presentationPreserves_univ (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (h : PresentationPreserves L p Set.univ) : IsMoveOverForm L p.τ := fun y d => by
  obtain ⟨c, -, hc⟩ := h y trivial d
  exact ⟨c, hc⟩
end

theorem isPresentationOverForm_of_isPresentationAt {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} (hok : IsAdmissibleLevel A L) {S : Subalgebra L.valuation.integer L.FormField} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K}
    (h : IsPresentationAt A L S p) : IsPresentationOverForm L p := by
  rcases h with rfl | ⟨m, hm, i, rfl, -⟩
  · exact ⟨isMoveOverForm_of_presentationPreserves_univ L _ hok.tor, ⟨1, by rw [map_one, A.c.isTor.1]⟩⟩
  · exact ⟨isMoveOverForm_of_presentationPreserves_univ L _ (hok.pres m hm i).2.1, (hok.pres m hm i).2.2⟩

theorem isPresentationAt_mono {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {S S' : Subalgebra L.valuation.integer L.FormField} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K}
    (h : IsPresentationAt A L S p) (hS : S ≤ S') : IsPresentationAt A L S' p := by
  rcases h with rfl | ⟨m, hm, i, rfl, hle⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, hm, i, rfl, hle.trans hS⟩

theorem isPresentationAt_of_dominates (hs : ExistsFormModelOfDefinedOverForm.{u}) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hok : IsAdmissibleLevel A L)
    {S T : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ L.formSpace A.variety) (hT : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra T) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates T S) {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K}
    (h : IsPresentationAt A L T p) : IsPresentationAt A L S p := by
  rcases h with rfl | ⟨m, hm, i, rfl, hle⟩
  · exact Or.inl rfl
  · obtain ⟨s⟩ := hs kk g g.E₀ A.K A.variety L A.F.var hok.cov
    obtain ⟨R₀, ⟨hR₀, hd₀⟩, -⟩ := hB.centre hT hle
    obtain ⟨R, hR, hRe⟩ := s.loc R₀ ((s.chart (m.A i) (m.chart i).1 (m.chart i).2.1 (hok.pres m hm i).1).2 hR₀)
    have e : S = R₀ := hV.dom_eq hok.var hS ⟨R, hR, hRe.symm⟩ hT hdom hd₀
    exact Or.inr ⟨m, hm, i, rfl, by rw [e]; exact (hB.spec_iff.1 hR₀).2.1⟩

structure GroundValuationHypotheses (g : RankOneBase kk) : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE
  tor : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE
  keep : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE

end Desingularization.SemistableReduction.LevelIdeals
