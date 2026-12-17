import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomialUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_radical_of_pow_mem {R : Subalgebra vk.integer K} {S : Set K} {y : K} {n : ℕ} (hy : y ∈ R) (h : y ^ n ∈ radical R S) :
    y ∈ radical R S := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hy, n * m, by rw [pow_mul]; exact hm⟩

theorem pow_mem_monomials {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} (h : π z ⊆ z) {x : K} (hx : x ∈ monomials π z) (n : ℕ) :
    x ^ n ∈ monomials π z := by
  induction n with
  | zero => simpa using one_mem_monomials h
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hx

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom vk K σ} {z ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K}

theorem Hypotheses.radical_ideal_eq_of_radical_larger_eq (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (H : Hypotheses τ z ξ π) {m x : K} (hm : m ∈ ξ)
    (hx : x ∈ monomials π z) (hmx : IsUnitIn ξ (m / x)) (hrm : radical ξ (π ξ) = radical ξ {m}) :
    radical z (π z) = radical z {x} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro f ⟨hf, n, hn⟩
    have : f ^ n ∈ radical z {x} := by
      have h2 : span z (π z) ⊆ radical z {x} := by
        calc span z (π z) ⊆ span z (radical z {x}) := span_mono hx.2.2
          _ = _ := span_radical
      exact h2 hn
    exact mem_radical_of_pow_mem hf this
  · have hxr : x ∈ radical z (π z) := by
      obtain ⟨-, N, hN⟩ : m ∈ radical ξ (π ξ) := by
        rw [hrm]; exact subset_radical (Set.singleton_subset_iff.mpr hm) rfl
      rw [H.ext, span_span_self] at hN
      have hxN : x ^ N ∈ span ξ (π z) := by
        have hm0 : m ≠ 0 := fun h => hmx.2.1 (by rw [h, zero_div])
        have : x ^ N = (x / m) ^ N * m ^ N := by rw [← mul_pow, div_mul_cancel₀ x hm0]
        rw [this]
        refine mul_mem_span (pow_mem ?_ N) hN
        have := (isUnitIn_inv hmx).1; rwa [inv_div] at this
      have hI := hK.krad τ H.keep H.sub H.hrad
      have := hK.ff τ H.move H.pt H.keep H.gen H.lev ⟨{x ^ N}, Set.finite_singleton _, rfl⟩ (by intro f hf; exact hf.1)
        (span_subset_subalgebra_of_subset (Set.singleton_subset_iff.mpr (pow_mem hx.1 N))) span_radical (span_span_self _ _) hI
        (H.mapsCoeffsInto_span_singleton_of_mem_monomials hK (pow_mem_monomials H.sub hx N)) (by
          rw [span_span_of_le (H.le hB)]
          calc span ξ {x ^ N} ⊆ span ξ (span ξ (π z)) := span_mono (Set.singleton_subset_iff.mpr hxN)
            _ = span ξ (π z) := span_span_self _ _
            _ ⊆ span ξ (radical z (π z)) := span_mono (subset_radical H.sub))
      exact mem_radical_of_pow_mem hx.1 (this (subset_span z _ rfl))
    rintro f ⟨hf, n, hn⟩
    have h2 : span z {x} ⊆ radical z (π z) := by
      calc span z {x} ⊆ span z (radical z (π z)) := span_mono (Set.singleton_subset_iff.mpr hxr)
        _ = _ := span_radical
    exact mem_radical_of_pow_mem hf (h2 hn)

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
