import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [CharZero Λ] (p : ℕ) [Fact p.Prime]

def PullToExtensionInvertibleOfTorsor : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (J : IdealSheaf Λ K), IsRadiusTorsorFrame F F.X F.π unitIdeal r₀ T F₂ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ →
    IsCoherentIdeal F.X J → F.G.IsHomogeneousIdeal F.X J → (∀ R ∈ F.X, ∃ f ∈ R, f ≠ 0 ∧ J R = spanIn R {f}) →
    IsCoherentIdeal F₂.X (pullToExtension F.X J) ∧ F₂.G.IsHomogeneousIdeal F₂.X (pullToExtension F.X J) ∧
      (∀ R ∈ F₂.X, ∃ f ∈ R, f ≠ 0 ∧ pullToExtension F.X J R = spanIn R {f}) ∧
      ∀ S : Subalgebra Λ K₂, IsLocalSubalgebra S → (∃ R ∈ F₂.X, Dominates S R) → pullback F₂.X (pullToExtension F.X J) S = pullToExtension F.X J S

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
