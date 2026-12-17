import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LaurentMonomialUnits
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {S : Set K} {y : K} {n : ℕ} (hy : y ∈ R) (h : y ^ n ∈ radicalIn R S) :
    y ∈ radicalIn R S := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hy, n * m, by rw [pow_mul]; exact hm⟩

theorem pow_mem_monomials {π : IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ z) {x : K} (hx : x ∈ monomials π z) (n : ℕ) :
    x ^ n ∈ monomials π z := by
  induction n with
  | zero => simpa using one_mem_monomials h
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hx

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.radicalIn_eq_radicalIn_singleton (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m x : K} (hm : m ∈ ξ)
    (hx : x ∈ monomials π z) (hmx : IsUnitIn ξ (m / x)) (hrm : radicalIn ξ (π ξ) = radicalIn ξ {m}) :
    radicalIn z (π z) = radicalIn z {x} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro f ⟨hf, n, hn⟩
    have : f ^ n ∈ radicalIn z {x} := by
      have h2 : spanIn z (π z) ⊆ radicalIn z {x} := by
        calc spanIn z (π z) ⊆ spanIn z (radicalIn z {x}) := spanIn_mono hx.2.2
          _ = _ := spanIn_radicalIn
      exact h2 hn
    exact mem_radicalIn_of_pow_mem hf this
  · have hxr : x ∈ radicalIn z (π z) := by
      obtain ⟨-, N, hN⟩ : m ∈ radicalIn ξ (π ξ) := by
        rw [hrm]; exact subset_radicalIn (Set.singleton_subset_iff.mpr hm) rfl
      rw [H.ext, spanIn_idem] at hN
      have hxN : x ^ N ∈ spanIn ξ (π z) := by
        have hm0 : m ≠ 0 := fun h => hmx.2.1 (by rw [h, zero_div])
        have : x ^ N = (x / m) ^ N * m ^ N := by rw [← mul_pow, div_mul_cancel₀ x hm0]
        rw [this]
        refine mul_mem_spanIn (pow_mem ?_ N) hN
        have := (isUnitIn_inv hmx).1; rwa [inv_div] at this
      have hI := hK.krad τ H.keep H.sub H.hrad
      have := hK.ff τ H.move H.pt H.keep H.gen (fun f (hf : f ∈ radicalIn z (π z)) => hf.1)
        (spanIn_subset_of_subset (Set.singleton_subset_iff.mpr (pow_mem hx.1 N))) spanIn_radicalIn (spanIn_idem _ _) hI
        (H.preserves_spanIn_singleton hK (pow_mem_monomials H.sub hx N)) (by
          rw [spanIn_spanIn_of_le (H.le_localization hB)]
          calc spanIn ξ {x ^ N} ⊆ spanIn ξ (spanIn ξ (π z)) := spanIn_mono (Set.singleton_subset_iff.mpr hxN)
            _ = spanIn ξ (π z) := spanIn_idem _ _
            _ ⊆ spanIn ξ (radicalIn z (π z)) := spanIn_mono (subset_radicalIn H.sub))
      exact mem_radicalIn_of_pow_mem hx.1 (this (subset_spanIn z _ rfl))
    rintro f ⟨hf, n, hn⟩
    have h2 : spanIn z {x} ⊆ radicalIn z (π z) := by
      calc spanIn z {x} ⊆ spanIn z (radicalIn z (π z)) := spanIn_mono (Set.singleton_subset_iff.mpr hxr)
        _ = _ := spanIn_radicalIn
    exact mem_radicalIn_of_pow_mem hf (h2 hn)

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
