import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Mathlib
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def StrictnessOfToricRefinement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE

def InductionInputsOfToricRefinement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasCodimDimAddRank g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingAlongSliceForAllFrames g.vE ∧
      Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingForFamiliesOfCodim g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeModelOfBallRadiusOfCodim g.vE

def RelativeResolutionByInduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasCodimDimAddRank g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingAlongSliceForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingForFamiliesOfCodim g.vE →
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeModelOfBallRadiusOfCodim g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n →
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExtensionPropertyOfDimLe g.vE n

theorem fieldLevel_of_localCubeRefinement_of_boundingIdeal (T : ∀ (kk : Type u) [Field kk], RankOneBase kk → Prop)
    (hT : Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
      (g : RankOneBase kk), T kk g)
    (hLC : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
      Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → T kk g → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n)
    (hCh : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
      Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n)
    (hSt : StrictnessOfToricRefinement.{u}) (hLo : InductionInputsOfToricRefinement.{u}) (hI : RelativeResolutionByInduction.{u}) : RelativeExtensionOfResolution.{u} := by
  intro hTR p _ kk _ _ _ g hA rft ssr n
  obtain ⟨h1, h2, h3, h4, h5⟩ := hLo p kk g rft ssr
  have st := hSt p kk g hA rft ssr
  have t := hT hTR p kk g
  exact hI p kk g rft h1 h2 h3 h4 h5 st n (hCh p kk g rft ssr t st n) (hLC p kk g rft t n)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
