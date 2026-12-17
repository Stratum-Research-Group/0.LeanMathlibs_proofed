import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.CenteredChartExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
universe u

variable (k : Type u) [CommRing k]

def DivisorIdealFinitelyGenerated : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] {m : ℕ}
  (D : Fin m → Set (Subalgebra k K)) (A : Subalgebra k K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → (∀ i, (D i).Finite) →
  (∀ i, ∀ O ∈ D i, IsDVRSubalgebra O) → ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ ∀ R' ∈ spec A, allDivisorsIdeal D R' = spanIn R' T

variable {k}
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_singleton_unit_mul [IsNoetherianRing k] [FaithfulSMul k K] {R : Subalgebra k K} {u m : K} (hu : IsUnitIn R u) : spanIn R {u * m} = spanIn R {m} := by
  ext z
  rw [mem_spanIn_singleton_iff, mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r * ⟨u, hu.1⟩, by push_cast; ring⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r * ⟨u⁻¹, hu.2.2⟩, ?_⟩
    push_cast
    field_simp [hu.2.1]

theorem spanIn_mul_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R {f | ∃ a ∈ spanIn R S, ∃ b ∈ spanIn R T, f = a * b} =
      spanIn R {f | ∃ a ∈ S, ∃ b ∈ T, f = a * b} := by
  have e1 : {f | ∃ a ∈ spanIn R S, ∃ b ∈ spanIn R T, f = a * b} =
      ((Submodule.span R S : Set K) * (Submodule.span R T : Set K)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_mul, spanIn]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  have e2 : {f | ∃ a ∈ S, ∃ b ∈ T, f = a * b} = S * T := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  change ((Submodule.span R {f | ∃ a ∈ spanIn R S, ∃ b ∈ spanIn R T, f = a * b} : Submodule R K) : Set K) =
    ((Submodule.span R {f | ∃ a ∈ S, ∃ b ∈ T, f = a * b} : Submodule R K) : Set K)
  rw [e1, e2, ← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]

theorem mem_spec_away_of_away_le [IsNoetherianRing k] [FaithfulSMul k K] {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {b s : K}
    (hb : b ∈ A) (hb0 : b ≠ 0) (hs : s ∈ A) (hs0 : s ≠ 0) (hle : away A b ≤ away A s) {R' : Subalgebra k K}
    (hR' : R' ∈ spec (away A s)) : R' ∈ spec (away A b) := by
  rw [((chartAxioms_of_isNoetherianRing k).away_chart hA hs hs0).2] at hR'
  rw [((chartAxioms_of_isNoetherianRing k).away_chart hA hb hb0).2]
  have hle' : away A s ≤ R' := away_le_of_isUnitIn ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR'.1).2.1 hR'.2
  exact ⟨hR'.1, ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR'.1).2.1 hb, hb0, hle' (hle (inv_mem_away A b))⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.CenteredChartExistence
