import Foliation.Curves.GlobalStep.CentreOnFirstBlowupAndValueBounds

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section arith

theorem height_le_of_least_value_bounds {m n M : ℕ} {Av Apv aφ aT1 aeh af' : ℤ} (haeh : 0 ≤ aeh)
    (hAv : min ((m : ℤ) * (n * aφ)) (n * aT1) ≤ Av)
    (hA1 : Apv ≤ m * (n * af')) (hf' : af' ≤ aeh + M * aφ)
    (hA2 : Apv ≤ M * (n * aT1)) : Apv - M * Av ≤ m * n * aeh := by
  have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg _
  have hmn : (0 : ℤ) ≤ (m : ℤ) * n := by positivity
  rcases min_le_iff.1 hAv with h | h
  · have h1 := mul_le_mul_of_nonneg_left h hM
    have h2 := mul_le_mul_of_nonneg_left hf' hmn
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left h hM
    have h2 : (0 : ℤ) ≤ m * n * aeh := mul_nonneg hmn haeh
    nlinarith

theorem upper_bound_int_inequality {m N M n m₀ m01 : ℕ} (hm₀ : 0 < m₀) (hm01 : 0 < m01)
    {alDf af ag01 ag01' aeh ag0 aG ag Av Apv : ℤ}
    (F1 : (m01 : ℤ) * alDf ≤ m01 * af + ag01)
    (F2 : (m₀ : ℤ) * ag01 = m01 * ag01')
    (F3 : (m₀ : ℤ) * aeh + N * ag01' = N * ag0)
    (F4 : (m₀ : ℤ) * aG = m * ag0)
    (F5 : (m : ℤ) * ag = n * aG)
    (F6 : Apv - M * Av ≤ m * n * aeh) :
    ((m * N : ℕ) : ℤ) * (n * alDf - ag) + (Apv - M * Av) ≤ ((m * N : ℕ) : ℤ) * (n * af) := by
  push_cast
  have hm₀' : (0 : ℤ) < m₀ := by exact_mod_cast hm₀
  have hm01' : (0 : ℤ) < m01 := by exact_mod_cast hm01
  have h0 := mul_le_mul_of_nonneg_left F1 hm₀'.le
  have h1 : (m01 : ℤ) * (m₀ * alDf) ≤ m01 * (m₀ * af + ag01') := by nlinarith
  have h1' : (m₀ : ℤ) * alDf ≤ m₀ * af + ag01' := le_of_mul_le_mul_left h1 hm01'
  have hmNn : (0 : ℤ) ≤ (m : ℤ) * N * n := by positivity
  have h2 : (m : ℤ) * N * n * (m₀ * alDf - m₀ * af - ag01') ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hmNn (by linarith)
  have h3 : (m₀ : ℤ) * (Apv - M * Av - m * n * aeh) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm₀'.le (by linarith)
  have key : (m₀ : ℤ) * ((m * N) * (n * alDf - ag) + (Apv - M * Av) - (m * N) * (n * af)) =
      (m : ℤ) * N * n * (m₀ * alDf - m₀ * af - ag01') + m₀ * (Apv - M * Av - m * n * aeh) := by
    linear_combination (-((N : ℤ) * m₀)) * F5 + ((m : ℤ) * n) * F3 - ((N : ℤ) * n) * F4
  have h4 : (m₀ : ℤ) * ((m * N) * (n * alDf - ag) + (Apv - M * Av) - (m * N) * (n * af)) ≤ m₀ * 0 := by
    rw [key, mul_zero]; linarith
  have := le_of_mul_le_mul_left h4 hm₀'
  linarith

end arith

section bounds
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
  {G : GluingSecondBlowupData D X W β} {ν : AddValuation K (WithTop ℤ)} {R₀ : Subalgebra k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L)

theorem min_le_valuation_of_mem_firstTauIdeal {T : ℤ} (hT : d.μ d.tauRoot = T) (hstrict : ∀ g : L, g ≠ 0 → d.μ g < d.μ (d.chart.δ g) + T)
    (b : WithTop ℤ) (hb : ∀ i, b ≤ d.μ (algebraMap K L (d.firstGens i))) :
    ∀ x ∈ d.firstTauIdeal, min (G.divisorData.tauMult • b) (d.μ (algebraMap K L (d.chart.T d.boundaryIndex))) ≤ d.μ x := by
  intro x hx
  unfold ValuationChartData.firstTauIdeal at hx
  rw [SetLike.mem_coe, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hP := min_le_valuation_of_mem_span_tauBracketGenerators d.μ d.chart.δ d.chart.A' d.nonneg_on_integralClosure d.tauRoot T hT hstrict (fun i => algebraMap K L (d.firstGens i)) b hb
  have h1 := nsmul_le_valuation_of_mem_pow d.μ d.chart.A' d.nonneg_on_integralClosure _ b hP G.divisorData.tauMult y hy
  have h2 := valuation_le_of_mem_span_singleton d.μ d.chart.A' d.nonneg_on_integralClosure _ z hz
  exact le_trans (min_le_min h1 h2) (AddValuation.map_add d.μ y z)

theorem gen_pow_mem_secondTauIdeal (i : Fin d.numSecondGens) : (algebraMap K L (d.secondGens i)) ^ G.divisorData.tauMult ∈ d.secondTauIdeal := by
  unfold ValuationChartData.secondTauIdeal
  rw [SetLike.mem_coe]
  refine Submodule.mem_sup_left (Submodule.pow_mem_pow _ (Submodule.subset_span ?_) _)
  simpa using mem_tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.secondGens i)) 0 i

theorem boundaryEquation_pow_mem_secondTauIdeal : (algebraMap K L (d.chart.T d.boundaryIndex)) ^ G.divisorData.twistExp ∈ d.secondTauIdeal := by
  unfold ValuationChartData.secondTauIdeal
  rw [SetLike.mem_coe]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

end bounds

end Foliation.Curves.GlobalStep
