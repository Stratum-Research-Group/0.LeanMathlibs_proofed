import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltExistence
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SmoothHomogeneousLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JouanolouTrick
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsLocallyTrivialGradedFibration {j j' : ℕ} (G : TorusGrading Λ K j) (G' : TorusGrading Λ K' j') (X : PointSpace Λ K) (X' : PointSpace Λ K') : Prop :=
  ∀ R' ∈ X', ∃ (Ach : Subalgebra Λ K) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K'),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ G.IsHomogeneous Ach ∧ spec Ach ⊆ X ∧ AlgebraicIndependent K z ∧ (∀ i, ∃ g, z i ∈ G'.pc g) ∧
    R' ∈ spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})) ∧
    spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})) =
      {R'' | R'' ∈ X' ∧ ∀ a ∈ Ach, algebraMap K K' a ∈ R''}
end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.JouanolouAffineReplacement (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj), Nonempty (QuasiProjectiveSections F) →
    (∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
    ∃ (K₁ : Type u) (_ : Field K₁) (_ : Algebra K K₁) (_ : Algebra Λ K₁) (_ : IsScalarTower Λ K K₁)
      (_ : FaithfulSMul Λ K₁) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ ∧ F₁.X = spec A₁ ∧ IsSurjectiveOnLocalRings F.X F₁.X ∧ IsLocallyTrivialGradedFibration F.G F₁.G F.X F₁.X ∧ F₁.p = F.p ∧
      (∀ R₁ ∈ F₁.X, pullback F₁.X F₁.π R₁ = pullToExtension F.X (pullback F.X F.π) R₁) ∧
      (∀ (l : Fin jj → ℤ) (f : K), f ∈ F.G.pc l → algebraMap K K₁ f ∈ F₁.G.pc l) ∧
      (∀ R₁ ∈ F₁.X, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R₁)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
