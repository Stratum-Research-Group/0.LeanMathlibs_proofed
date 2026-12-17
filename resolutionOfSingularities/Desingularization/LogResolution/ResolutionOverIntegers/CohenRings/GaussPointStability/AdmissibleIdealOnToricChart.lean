import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartBoundaryGeneratorPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartValuativeCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.exists_fin_range_eq_of_finite {α : Type u} {S : Set α} (hS : S.Finite) : ∃ (r : ℕ) (e : Fin r → α), Set.range e = S := by
  obtain ⟨s, rfl⟩ := hS.exists_finset_coe
  refine ⟨s.card, fun i => (s.equivFin.symm i : α), ?_⟩
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  · intro hz
    exact ⟨s.equivFin ⟨z, hz⟩, by simp⟩

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.exists_forall_mul_chartBoundaryGenerator_pow_mem (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (c : ZariskiChart p F₀.π F₀.X)
    {A : Subalgebra k K'} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hcA : mapToExtensionField (K' := K') c.A ≤ A) (hAX : spec A ⊆ X'.F.X)
    {r : ℕ} {χ : Fin r → K'} (hχ : ∀ i, IsLaurentMonomial c X'.v (χ i)) :
    ∃ K₀ : ℕ, ∀ i, χ i * chartBoundaryGenerator (K' := K') c ^ K₀ ∈ A := by
  choose n hn using fun i => exists_chartBoundaryGenerator_pow_mul_mem hB hPt hM c hA hcA hAX (hχ i)
  refine ⟨∑ i, n i, fun i => ?_⟩
  have hle : n i ≤ ∑ j, n j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' hle, pow_add, ← mul_assoc, mul_comm (χ i)]
  exact mul_mem (hn i) (pow_mem (chartBoundaryGenerator_mem_of_le c hcA) _)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
