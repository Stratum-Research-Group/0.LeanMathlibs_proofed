import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.JoinAtBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.Patching Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization
universe u

def PrincipalFamilyWithoutLeaves (G : Desingularization.Patching.UniformizationData) (i : ℕ) : Prop :=
  ∀ (K₀ : Set (G.L i)) (ψ : G.QFunction i) (a' a : ℝ) (I : G.LogFunctionIndex i) (s₀ : G.Str i),
    Desingularization.Patching.UniformizationData.IsSaturated K₀ → a' < a → K₀ ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction s₀ ψ → ∃ t₀ : G.Str i, Desingularization.Patching.UniformizationData.IsPrincipalizationOf s₀ K₀ I t₀

section
variable (k : Type u) [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k] (p : ℕ) [Fact p.Prime]

def IsQuasiProjectiveBaseWithChar {K : Type u} [Field K] [Algebra k K] (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) : Prop := B.F.p = p ∧ IsQuasiProjective B.F.X

def IsAdaptedPerfectValuation {K : Type u} [Field K] [Algebra k K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    [Algebra k (WittVector p O)] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V ∧ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V ∧ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResClasses V) ∧
    ∀ (l : ℕ) (K' : Type u) [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
      (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F l K'), Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeCoveredByUntiltPoints V X'.F

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
