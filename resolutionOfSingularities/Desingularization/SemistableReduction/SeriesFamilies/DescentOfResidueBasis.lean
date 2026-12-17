import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomialUnits
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def IsResidueSeparating (R : Subalgebra k K) {d : ℕ} (W : Fin d → K) : Prop :=
  ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ Desingularization.LogRegularModels.nonUnits R ∧
    Desingularization.LogRegularModels.IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))
end

variable (k : Type u) [Field k]
def ExistsLiftedSeparatingResidueBasis : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K), IsPoint z →
  ∃ (d' : ℕ) (W' : Fin d' → K), Desingularization.LogRegularModels.IsResidueTranscendenceBasis z W' ∧ IsResidueSeparating z W'

variable {k} {K : Type u} [Field K] [Algebra k K]

theorem mem_radical_of_pow_mem {R : Subalgebra k K} {S : Set K} {y : K} {n : ℕ} (hy : y ∈ R) (h : y ^ n ∈ Desingularization.LogRegularModels.radical R S) :
    y ∈ Desingularization.LogRegularModels.radical R S := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hy, n * m, by rw [pow_mul]; exact hm⟩

theorem pow_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ z) {x : K} (hx : x ∈ Desingularization.LogRegularModels.monomials π z) (n : ℕ) :
    x ^ n ∈ Desingularization.LogRegularModels.monomials π z := by
  induction n with
  | zero => simpa using one_mem_monomials h
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hx

section
variable {σ : Type} [Finite σ] {τ : SeriesAlgHom k K σ} {z ξ : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem DescentHypotheses.radical_eq_radical_singleton (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {m x : K} (hm : m ∈ ξ)
    (hx : x ∈ Desingularization.LogRegularModels.monomials π z) (hmx : Desingularization.LogRegularModels.IsUnitIn ξ (m / x)) (hrm : Desingularization.LogRegularModels.radical ξ (π ξ) = Desingularization.LogRegularModels.radical ξ {m}) :
    Desingularization.LogRegularModels.radical z (π z) = Desingularization.LogRegularModels.radical z {x} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro f ⟨hf, n, hn⟩
    have : f ^ n ∈ Desingularization.LogRegularModels.radical z {x} := by
      have h2 : Desingularization.LogRegularModels.spanIn z (π z) ⊆ Desingularization.LogRegularModels.radical z {x} := by
        calc Desingularization.LogRegularModels.spanIn z (π z) ⊆ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.radical z {x}) := span_mono hx.2.2
          _ = _ := span_radical
      exact h2 hn
    exact mem_radical_of_pow_mem hf this
  · have hxr : x ∈ Desingularization.LogRegularModels.radical z (π z) := by
      obtain ⟨-, N, hN⟩ : m ∈ Desingularization.LogRegularModels.radical ξ (π ξ) := by
        rw [hrm]; exact subset_radical (Set.singleton_subset_iff.mpr hm) rfl
      rw [H.ext, span_idem] at hN
      have hxN : x ^ N ∈ Desingularization.LogRegularModels.spanIn ξ (π z) := by
        have hm0 : m ≠ 0 := fun h => hmx.2.1 (by rw [h, zero_div])
        have : x ^ N = (x / m) ^ N * m ^ N := by rw [← mul_pow, div_mul_cancel₀ x hm0]
        rw [this]
        refine mul_mem_span (pow_mem ?_ N) hN
        have := (isUnit_inv hmx).1; rwa [inv_div] at this
      have hI := hK.krad τ H.keep H.sub H.hrad
      have := hK.ff τ H.move H.pt H.keep H.gen (by intro f hf; exact hf.1)
        (span_subset_subalgebra (Set.singleton_subset_iff.mpr (pow_mem hx.1 N))) span_radical (span_idem _ _) hI
        (H.preservesCoeffs_span_singleton hK (pow_mem_monomials H.sub hx N)) (by
          rw [span_span_of_le (H.le hB)]
          calc Desingularization.LogRegularModels.spanIn ξ {x ^ N} ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.spanIn ξ (π z)) := span_mono (Set.singleton_subset_iff.mpr hxN)
            _ = Desingularization.LogRegularModels.spanIn ξ (π z) := span_idem _ _
            _ ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.radical z (π z)) := span_mono (subset_radical H.sub))
      exact mem_radical_of_pow_mem hx.1 (this (subset_span z _ rfl))
    rintro f ⟨hf, n, hn⟩
    have h2 : Desingularization.LogRegularModels.spanIn z {x} ⊆ Desingularization.LogRegularModels.radical z (π z) := by
      calc Desingularization.LogRegularModels.spanIn z {x} ⊆ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.radical z (π z)) := span_mono (Set.singleton_subset_iff.mpr hxr)
        _ = _ := span_radical
    exact mem_radical_of_pow_mem hf (h2 hn)

end

end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
