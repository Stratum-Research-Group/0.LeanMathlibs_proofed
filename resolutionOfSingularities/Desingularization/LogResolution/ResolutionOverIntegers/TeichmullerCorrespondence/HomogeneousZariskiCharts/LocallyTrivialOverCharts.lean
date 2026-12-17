import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

def awayMixedLaurentExtension (A : Subalgebra Λ K) (h : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') : Subalgebra Λ K' :=
  Algebra.adjoin Λ (((mapToExtensionField (K' := K') (adjoinInverse A h) : Subalgebra Λ K') : Set K') ∪ Set.range z ∪
    {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})

def IsLocallyTrivialOverEveryChart {j j' : ℕ} (G : TorusGrading Λ K j) (G' : TorusGrading Λ K' j') (X : PointSpace Λ K) (X' : PointSpace Λ K') : Prop :=
  ∀ R' ∈ X', ∀ (A R : Subalgebra Λ K), IsNormalAffineChart A → G.IsHomogeneous A → spec A ⊆ X → R ∈ spec A → Dominates (comapBase R') R →
    ∃ (h : K) (l : Fin j → ℤ) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K'),
      h ∈ A ∧ h ∈ G.pc l ∧ h ≠ 0 ∧ R ∈ spec (adjoinInverse A h) ∧ AlgebraicIndependent K z ∧ (∀ i, ∃ g, z i ∈ G'.pc g) ∧
      R' ∈ spec (awayMixedLaurentExtension A h z) ∧ spec (awayMixedLaurentExtension A h z) = {R'' | R'' ∈ X' ∧ ∀ a ∈ adjoinInverse A h, algebraMap K K' a ∈ R''}
end

def HasCommonHomogeneousPrincipalOpens (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] (j : ℕ) (G : TorusGrading Λ K j) (X : PointSpace Λ K) (A A' R : Subalgebra Λ K),
    IsNormalVariety X → IsNormalAffineChart A → IsNormalAffineChart A' → G.IsHomogeneous A → G.IsHomogeneous A' → spec A ⊆ X → spec A' ⊆ X → R ∈ spec A → R ∈ spec A' →
    ∃ (h h' : K) (l l' : Fin j → ℤ), h ∈ A ∧ h' ∈ A' ∧ h ∈ G.pc l ∧ h' ∈ G.pc l' ∧ h ≠ 0 ∧ h' ≠ 0 ∧
      adjoinInverse A h = adjoinInverse A' h' ∧ R ∈ spec (adjoinInverse A h)

def LocallyTrivialOverEveryChartOfSome (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K K' : Type u) [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (j j' : ℕ)
    (G : TorusGrading Λ K j) (G' : TorusGrading Λ K' j') (X : PointSpace Λ K) (X' : PointSpace Λ K'),
    IsNormalVariety X → IsNormalVariety X' → IsLocallyProductAffineTorusGraded G G' X X' → IsLocallyTrivialOverEveryChart G G' X X'

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
