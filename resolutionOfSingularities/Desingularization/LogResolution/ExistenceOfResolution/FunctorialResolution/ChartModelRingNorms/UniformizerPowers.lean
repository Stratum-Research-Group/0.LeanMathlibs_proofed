import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.MaximalNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.UniformizerPowers
open NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_uniformizer_pow_mem_span {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] (R : Subalgebra Λ K') {Q Q' : Type u}
    [CommRing Q] [CommRing Q'] (ι : R →+* Q') (hι : Function.Bijective ι) (φ : Q →+* Q') (T : Finset K')
    (tf : T → R) (htf : ∀ f, ((tf f : R) : K') = f) (I : Ideal Q) (e : ℕ)
    (hspan : Ideal.span (Set.range fun f => ι (tf f)) = Ideal.map φ (I ^ e)) (πR : R) (x : Q) (hx : φ x = ι πR)
    (M : ℕ) (hM : x ^ M ∈ I) :
    ∃ m : ℕ, ∃ c : T → K', ((πR : K')) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ R := by
  classical
  refine ⟨M * e, ?_⟩
  have h1 : ι (πR ^ (M * e)) ∈ Ideal.map φ (I ^ e) := by
    rw [map_pow, ← hx, ← map_pow, pow_mul]
    exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hM e)
  rw [← hspan, Set.range_comp' ι tf, ← Ideal.map_span] at h1
  have h2 : πR ^ (M * e) ∈ Ideal.span (Set.range tf) := by
    rw [← Ideal.comap_map_of_bijective ι hι (I := Ideal.span (Set.range tf))]
    exact h1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h2
  refine ⟨fun f => (c f : K'), ?_, fun f => (c f).2⟩
  have := congrArg (fun y : R => R.val y) hc
  simp only [smul_eq_mul, map_sum, map_mul, map_pow, Subalgebra.coe_val] at this
  rw [← this]
  exact Finset.sum_congr rfl fun f _ => by rw [htf]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_ne_zero_of_uniformizer_pow {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] (R : Subalgebra Λ K') (T : Finset K')
    (πR : K') (hπ : πR ≠ 0) (h : ∃ m : ℕ, ∃ c : T → K', πR ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ R) :
    ∃ f ∈ T, f ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨m, c, hc, -⟩ := h
  have : πR ^ m = 0 := by
    rw [hc]
    exact Finset.sum_eq_zero fun f _ => by rw [hne f f.2, mul_zero]
  exact hπ (pow_eq_zero_iff'.1 this).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.finsetSup_div_lt {n : ℕ} (a b : Fin n → ℝ≥0) (u : ℝ≥0) (hu : n = 0 → 0 < u)
    (h : ∀ i, (a i : ℝ) < (u : ℝ) * b i) : ((Finset.univ.sup fun i => a i / b i : ℝ≥0) : ℝ) < u := by
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact hu h0
    · have := h ⟨0, hpos⟩
      have h2 : (0 : ℝ) < (u : ℝ) * b ⟨0, hpos⟩ := lt_of_le_of_lt (NNReal.coe_nonneg _) this
      exact_mod_cast pos_of_mul_pos_left h2 (NNReal.coe_nonneg _)
  have key : (Finset.univ.sup fun i => a i / b i) < u := by
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 hu0.ne')]
    intro i _
    have hi := h i
    have hb : 0 < b i := by
      by_contra hb
      push Not at hb
      have : b i = 0 := le_antisymm hb zero_le
      rw [this, NNReal.coe_zero, mul_zero] at hi
      exact absurd hi (not_lt.2 (NNReal.coe_nonneg _))
    rw [div_lt_iff₀ hb]
    exact_mod_cast hi
  exact_mod_cast key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.UniformizerPowers
