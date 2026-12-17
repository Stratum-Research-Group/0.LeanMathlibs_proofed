import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JouanolouTrick
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']

def IsZariskiLocallyProduct (X : PointSpace Λ K) (X' : PointSpace Λ K') : Prop :=
  ∀ R' ∈ X', ∃ (Ach : Subalgebra Λ K) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K') (h : K'),
    IsNormalAffineChart Ach ∧ spec Ach ⊆ X ∧ AlgebraicIndependent K z ∧
    h ∈ Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪ {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹}) ∧
    h ≠ 0 ∧
    R' ∈ spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹})) ∧
    spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹})) ⊆ X'

def HasGenericFibers (X : PointSpace Λ K) (X' : PointSpace Λ K') : Prop :=
  ∀ R₀ ∈ X, ∃ η ∈ X', Dominates (comapBase η) R₀ ∧ ∀ R' ∈ X', Dominates (comapBase R') R₀ → R' ≤ η
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
