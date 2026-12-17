import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {jj : ℕ}

structure QuasiProjectiveSections (F : EquivariantBoundaryVariety Λ K jj) where
  M : ℕ
  s : Fin (M + 1) → K
  ne : ∀ i, s i ≠ 0
  hom : ∀ i, ∃ l, s i ∈ F.G.pc l
  aff : ∀ i, ∃ Ach, IsNormalAffineChart Ach ∧ F.G.IsHomogeneous Ach ∧ spec Ach = {R | R ∈ F.X ∧ ∀ l, s l / s i ∈ R}
  cover : ∀ R ∈ F.X, ∃ i, ∀ l, s l / s i ∈ R
end

def IsBoundaryConnected {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {jj : ℕ} (F : EquivariantBoundaryVariety Λ K jj) : Prop :=
  ∀ A B : Set (Subalgebra Λ K),
    (∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → (R ∈ A ∨ R ∈ B)) → Disjoint A B →
    (∀ R ∈ A, ∀ R' ∈ F.X, (1 : K) ∉ pullback F.X F.π R' → R' ≤ R → R' ∈ A) →
    (∀ R ∈ B, ∀ R' ∈ F.X, (1 : K) ∉ pullback F.X F.π R' → R' ≤ R → R' ∈ B) →
    (A ∩ {R | R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R} = ∅ ∨ B ∩ {R | R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R} = ∅)

def torusWeight (jj r : ℕ) (i : Fin r) : Fin (jj + r) → ℤ := fun l => if (l : ℕ) = jj + i then 1 else 0
def extendWeight (jj r : ℕ) (l : Fin jj → ℤ) : Fin (jj + r) → ℤ := fun l' => if h : (l' : ℕ) < jj then l ⟨l', h⟩ else 0

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
