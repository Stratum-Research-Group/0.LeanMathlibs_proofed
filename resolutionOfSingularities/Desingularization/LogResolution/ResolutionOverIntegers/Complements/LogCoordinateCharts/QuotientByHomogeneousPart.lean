import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousAwaySubsetAndNormality
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [CharZero Λ]

def QuotientByHomogeneousPartIsRegular : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (n : ℕ) (G : TorusGrading Λ K n)
  (B : Subalgebra Λ K), B.FG → IsFractionField B → G.IsHomogeneous B → ∀ q q0 : Ideal B, q.IsPrime → q0.IsPrime → q0 ≤ q →
  (∀ x : B, IsHomogeneous G (x : K) → x ∈ q → x ∈ q0) →
  (∀ (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → B), (∀ l ∈ s, (c l : K) ∈ G.pc l) →
    ∑ l ∈ s, c l ∈ q0 → ∀ l ∈ s, c l ∈ q0) →
  IsRegularLocalRing (localizationAt B q ⧸ q0.map (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.toLocalization B q))

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
