import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StrictSemistableHypotheses
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def CodimRankPatchingConditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasCodimDimAddRank g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingAlongSliceForAllFrames g.vE ∧
      Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingForFamiliesOfCodim g.vE ∧ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeModelOfBallRadiusOfCodim g.vE

def ExtendsEquivalenceOnSectorByInduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasCodimDimAddRank g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingAlongSliceForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingForFamiliesOfCodim g.vE →
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeModelOfBallRadiusOfCodim g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n →
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExtensionPropertyOfDimLe g.vE n

theorem groundExtensionProperty_of_induction (T : ∀ (kk : Type u) [Field kk], Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk → Prop)
    (hT : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
      (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), T kk g)
    (hLC : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → T kk g → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n)
    (hCh : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n)
    (hSt : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u}) (hLo : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CodimRankPatchingConditions.{u}) (hI : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExtendsEquivalenceOnSectorByInduction.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExtensionPropertyOfFieldExtensionProperty.{u} := by
  intro hTR p _ kk _ _ _ g hA rft ssr n
  obtain ⟨h1, h2, h3, h4, h5⟩ := hLo p kk g rft ssr
  have st := hSt p kk g hA rft ssr
  have t := hT hTR p kk g
  exact hI p kk g rft h1 h2 h3 h4 h5 st n (hCh p kk g rft ssr t st n) (hLC p kk g rft t n)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
