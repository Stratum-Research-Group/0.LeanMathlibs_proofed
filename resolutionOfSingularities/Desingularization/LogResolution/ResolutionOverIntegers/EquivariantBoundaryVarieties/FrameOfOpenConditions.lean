import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

def FrameOfHomogeneousOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V,
  F.IsBlowupModel W → IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByHomogeneousCharts V →
  ∃ F' : EquivariantBoundaryVariety k K j, F'.X = V ∧ F'.G = F.G ∧ F'.π = pullback F.X F.π ∧ F'.p = F.p

def FrameOfOpenTrivialGrading : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V,
  F.IsBlowupModel W → IsOpenSubspace V W → V.Nonempty →
  ∃ F' : EquivariantBoundaryVariety k K 0, F'.X = V ∧ F'.π = pullback F.X F.π ∧ F'.p = F.p ∧ F'.G.pc 0 = ⊤

def FrameOfOpenTubeEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j j' : ℕ) (F : EquivariantBoundaryVariety k K j)
  (F' : EquivariantBoundaryVariety k K j') W V, F.IsBlowupModel W → IsOpenSubspace V W → F'.X = V → F'.π = pullback F.X F.π →
  F'.tube V = F.tube V ∧ F'.normSphere = F.normSphere ∩ F.tube V

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
