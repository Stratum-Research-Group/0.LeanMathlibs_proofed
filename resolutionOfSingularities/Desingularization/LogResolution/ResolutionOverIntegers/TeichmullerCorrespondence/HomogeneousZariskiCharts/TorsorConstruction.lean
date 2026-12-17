import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

def IsTorsorConstruction {jj r N : ℕ} (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (E : Fin r → Subalgebra Λ K₁)
    (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁) (x : Fin N → Fin r → K₁) (lam : Fin r → K₂)
    (AA₀ : Subalgebra Λ K₂) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) : Prop :=
  IsNormalAffineChart A₁ ∧ F₁.X = spec A₁ ∧ (∀ R ∈ F₁.X, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R) ∧
  IsBoundaryDivisorData F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B x ∧ AlgebraicIndependent K₁ lam ∧
  IntermediateField.adjoin K₁ (Set.range lam) = ⊤ ∧ IsNormalAffineChart AA₀ ∧
  spec AA₀ = (⋃ a, spec (laurentChart (B a) (torusFiberCoords (x a) lam))) ∧
  (∀ (B' : Subalgebra Λ K₁) (x' : Fin r → K₁), IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B' x' →
    spec (laurentChart B' (torusFiberCoords x' lam)) = {R | R ∈ spec AA₀ ∧ ∀ b ∈ B', algebraMap K₁ K₂ b ∈ R}) ∧
  F₂.X = spec AA₀ ∧ F₂.p = F₁.p ∧ (∀ R, F₂.π R = spanIn R {∏ i, lam i ^ α i}) ∧
  (∀ (l : Fin jj → ℤ) (f : K₁), f ∈ F₁.G.pc l → algebraMap K₁ K₂ f ∈ F₂.G.pc (extendWeight jj r l)) ∧
  ∀ i, lam i ∈ F₂.G.pc (torusWeight jj r i)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
