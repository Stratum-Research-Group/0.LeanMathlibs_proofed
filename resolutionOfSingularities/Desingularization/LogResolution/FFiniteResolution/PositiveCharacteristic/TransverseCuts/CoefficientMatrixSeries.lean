import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MinorIdealExpansionStable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_sum_mul_of_mem_nonUnitsIn {ξ : Subalgebra k K} {c : ℕ} {y : Fin c → K} (hy : nonUnitsIn ξ = spanIn ξ (Set.range y))
    {f : K} (hf : f ∈ nonUnitsIn ξ) : ∃ g : Fin c → ξ, f = ∑ l, (g l : K) * y l := by
  rw [hy] at hf
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ξ).1 hf
  exact ⟨g, by rw [← hg]; rfl⟩

theorem mem_nonUnitsIn {ξ : Subalgebra k K} {c : ℕ} {y : Fin c → K} (hy : nonUnitsIn ξ = spanIn ξ (Set.range y))
    (i : Fin c) : y i ∈ nonUnitsIn ξ := by
  rw [hy]
  exact Submodule.subset_span ⟨i, rfl⟩

noncomputable def coeffMatrixSeries {ξ : Subalgebra k K} {σ : Type} {c : ℕ} (ρ : ξ →ₐ[k] K')
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) : Matrix (Fin c) (Fin c) (MvPowerSeries σ K') :=
  Matrix.of fun j l => (fun e => ρ (U e j l) : MvPowerSeries σ K')

theorem coeff_coeffMatrixSeries {ξ : Subalgebra k K} {σ : Type} {c : ℕ} (ρ : ξ →ₐ[k] K')
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) (e j l) : coeff e (coeffMatrixSeries ρ U j l) = ρ (U e j l) := rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MinorIdealExpansionStable
