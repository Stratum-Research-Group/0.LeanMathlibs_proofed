import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.FrameResolution
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureOfGoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableIdealNorm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]

def LevelGradingExists (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K), IsAdmissibleLevel A L → ∃ G : TorusGrading L.valuation L.FormField A.j,
    (∀ l x, x ∈ G.pc l ↔ L.incl x ∈ A.F.G.pc l) ∧ ∀ A' : Subalgebra L.valuation.integer L.FormField, IsGraded A L A' ↔ G.IsHomogeneousSubalgebra A'

def LevelTorusPresentationExists (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (G : TorusGrading L.valuation L.FormField A.j), (∀ l x, x ∈ G.pc l ↔ L.incl x ∈ A.F.G.pc l) →
    ∃ p : LocalPresentation L.valuation L.FormField, IsTorusPresentation G p ∧ ∀ I : Set L.FormField, PresentationPreserves L A.c.tor I → Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ I

theorem isOpenSubspace_levelModel_self {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : IdealSheaf L.valuation L.FormField} (hW : IsSeparatedVariety (levelModel A L 𝔰)) :
    IsOpenSubspace (levelModel A L 𝔰) (levelModel A L 𝔰) := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := hW
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨affineChart, hA0, hRA⟩ := hR'
  refine ⟨affineChart, hch affineChart hA0, hRA, ?_⟩
  rw [hX]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA0

end Desingularization.SemistableReduction.LevelIdeals
