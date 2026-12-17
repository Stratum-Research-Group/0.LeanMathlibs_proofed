import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable (p : ℕ)

def ExistsEtalePresentation : Prop :=
  ∀ (B K : Type u) [Field B] [CharP B p] [Field K] [Algebra B K] [Algebra.EssFiniteType B K] (m : ℕ)
    (y : Fin m → K) (S : Finset K), AlgebraicIndependent B y →
    (∀ g : K, IsSeparable (IntermediateField.adjoin B (Set.range y)) g) →
    ∃ G : Finset K, S ⊆ G ∧ (∀ l, y l ∈ G) ∧
      (∀ g : K, ∃ b : K, b ≠ 0 ∧ b ∈ Algebra.adjoin B (G : Set K) ∧ g * b ∈ Algebra.adjoin B (G : Set K)) ∧
      ∀ g ∈ Algebra.adjoin B (G : Set K), ∃ (s : ℕ) (c : Fin s → B) (J : Fin s → Fin m → Fin p) (r : Fin s → K),
        (∀ i, r i ∈ Algebra.adjoin B (G : Set K)) ∧ g = ∑ i, c i • (basisMonomial y (J i) * r i ^ p)

def PBasisMonomialsIndependent : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' : Subfield E)
    (A : Subring E) (j m s : ℕ) (u : Fin j → K') (w y : Fin m → E) (b : Fin s → E), IsClosed (K' : Set E) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → IsGaussVariables K' w → (∀ z ρ, MemTateAlgebra K' w ρ z → z ∈ A) → (∀ i, b i ∈ A) → (∀ l, y l ∈ A) →
    (∀ z ∈ A, ∃ c : Fin s → E, (∀ i, ∃ ρ, MemTateAlgebra K' w ρ (c i)) ∧ z = ∑ i, c i * b i) →
    (∀ z ∈ A, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → E, (∀ I J, c I J ∈ A) ∧
      z = ∑ I, ∑ J, basisMonomial (fun i => (u i : E)) I * basisMonomial y J * c I J ^ p) →
    ∀ c : (Fin j → Fin p) → (Fin m → Fin p) → E, (∀ I J, c I J ∈ A) →
      ∑ I, ∑ J, basisMonomial (fun i => (u i : E)) I * basisMonomial y J * c I J ^ p = 0 → c = 0

end Desingularization.SemistableReduction.AffinoidFrames
