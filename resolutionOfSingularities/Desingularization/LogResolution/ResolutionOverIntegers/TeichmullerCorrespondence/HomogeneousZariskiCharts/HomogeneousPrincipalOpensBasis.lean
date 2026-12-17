import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def LocalizationAwayIsChart (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] (n : ℕ) (G : TorusGrading Λ K n) (AA : Subalgebra Λ K) (g : K),
    IsNormalAffineChart AA → g ∈ AA → g ≠ 0 →
    IsNormalAffineChart (adjoinInverse AA g) ∧ spec (adjoinInverse AA g) = {R | R ∈ spec AA ∧ IsUnitIn R g} ∧
    (G.IsHomogeneous AA → (∃ l, g ∈ G.pc l) → G.IsHomogeneous (adjoinInverse AA g))

def PrincipalOpensFormBasis (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] (AA : Subalgebra Λ K) (O' : PointSpace Λ K) (R : Subalgebra Λ K),
    IsNormalAffineChart AA → IsOpenSubspace O' (spec AA) → R ∈ O' →
    ∃ g : K, g ∈ AA ∧ g ≠ 0 ∧ g⁻¹ ∈ R ∧ spec (adjoinInverse AA g) ⊆ O'

def HasHomogeneousPrincipalNeighbourhoods (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] (n : ℕ) (G : TorusGrading Λ K n) (AA A' R : Subalgebra Λ K),
    IsNormalAffineChart AA → G.IsHomogeneous AA → IsNormalAffineChart A' → G.IsHomogeneous A' → spec A' ⊆ spec AA → R ∈ spec A' →
    ∃ (h : K) (l : Fin n → ℤ), h ∈ AA ∧ h ∈ G.pc l ∧ h ≠ 0 ∧ h⁻¹ ∈ R ∧ (A' : Set K) ⊆ adjoinInverse AA h

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
