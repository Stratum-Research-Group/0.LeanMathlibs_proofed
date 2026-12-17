import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ApproximatingSequence
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
  {h : CoefficientHypotheses v θ ρ A W} {σ0 : K →+* F} {ρ' : ℝ≥0} {jH : A ⧸ primePow h →+* F}

theorem norm_mul_right (h : CoefficientHypotheses v θ ρ A W) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ) {a b : K} (ha : a ∈ A)
    (hb : b ∈ A) : generator v θ r (a * b) = generator v θ r a * generator v θ r b := by
  rw [generatorBound_eq, generatorBound_eq, generatorBound_eq, map_mul]
  exact bound_mul ((h.conv a ha).monotone hr) ((h.conv b hb).monotone hr)
    (by rw [← map_mul]; exact (h.conv _ (A.mul_mem ha hb)).monotone hr) hr0

theorem approx_base (hσ0 : ∀ x, ‖σ0 x‖₊ = v x) (O : ApproximatingSequence h σ0 ρ' jH) (g : A) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ x : A, ‖σ0 ((g : K) - W * x) - jH (Ideal.Quotient.mk (primePow h) g)‖₊ ≤ δ ∧
      generator v θ ρ' (W * x) ≤ generator v θ ρ' g := by
  have SN' := seminorm_norm h O.rle
  by_cases hg0 : generator v θ ρ' (g : K) = 0
  · have hv0 : v (g : K) = 0 := le_antisymm ((valuation_le_generatorBound h.const ((h.conv _ g.2).monotone O.rle)).trans
      hg0.le) zero_le
    have hg : (g : K) = 0 := (Valuation.zero_iff v).1 hv0
    have hg' : g = 0 := Subtype.ext hg
    refine ⟨0, ?_, ?_⟩ <;> simp [hg', norm_zero]
  have hgpos : 0 < generator v θ ρ' (g : K) := pos_iff_ne_zero.2 hg0
  set ε := min δ (generator v θ ρ' (g : K)) with hεdef
  have hε : 0 < ε := lt_min hδ hgpos
  obtain ⟨a, ha1, ha2, ha3⟩ := O.seq (Ideal.Quotient.mk (primePow h) g) ε hε
  have hQg : valuationH h (Ideal.Quotient.mk (primePow h) g) ≤ generator v θ ρ' (g : K) := by
    rw [valuation_mk]; exact bound_le_norm h O.rpos O.rle O.Wlt g.2
  set g1 : A := g - a with hg1
  have hQ1 : Q v θ ρ A W (g1 : K) = 0 := by
    rw [← mk_eq_zero h, hg1, map_sub, ha1, sub_self]
  obtain ⟨x, hx, -, hx2⟩ := h.div g1 g1.2 ε hε
  have hsmall : generator v θ ρ ((g1 : K) - W * x) ≤ ε := by
    rcases hx2 with hx2 | hx2
    · exact hx2
    · exfalso
      have := quot_minIndex h (A.sub_mem g1.2 (A.mul_mem h.WA hx)) hx2 hx
      rw [sub_add_cancel, hQ1] at this
      exact (ZeroIndex.valuation_pos hx2).ne' this.symm
  refine ⟨⟨x, hx⟩, ?_, ?_⟩
  · have e1 : σ0 ((g : K) - W * x) - jH (Ideal.Quotient.mk (primePow h) g) =
        σ0 ((g1 : K) - W * x) + (σ0 (a : K) - jH (Ideal.Quotient.mk (primePow h) g)) := by
      rw [hg1, show ((g - a : A) : K) = (g : K) - (a : K) from rfl]; simp only [map_sub]; ring
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hσ0]
      exact (valuation_le_generatorBound h.const (h.conv _ (A.sub_mem g1.2 (A.mul_mem h.WA hx)))).trans
        (hsmall.trans (min_le_left _ _))
    · rw [← nnnorm_neg, neg_sub]; exact ha2.trans (min_le_left _ _)
  · have h1 := SN'.sub g1 ⟨(g1 : K) - W * x, A.sub_mem g1.2 (A.mul_mem h.WA hx)⟩
    simp only at h1
    have h2 : ((g1 - ⟨(g1 : K) - W * x, A.sub_mem g1.2 (A.mul_mem h.WA hx)⟩ : A) : K) = W * x := by
      show (g1 : K) - ((g1 : K) - W * x) = W * x; ring
    rw [h2] at h1
    refine h1.trans (max_le ?_ ?_)
    · have h3 := SN'.sub g a
      refine h3.trans (max_le le_rfl (ha3.trans hQg))
    · exact (bound_le fun m => (bound_mono_radius O.rle m).trans
        (le_bound (h.conv _ (A.sub_mem g1.2 (A.mul_mem h.WA hx))) m)).trans
        (hsmall.trans (min_le_right _ _))

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
  {h : CoefficientHypotheses v θ ρ A W} {σ0 : K →+* F} {ρ' : ℝ≥0} {jH : A ⧸ primePow h →+* F}

theorem norm_pow_right (h : CoefficientHypotheses v θ ρ A W) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ) {a : K} (ha : a ∈ A)
    (M : ℕ) : generator v θ r (a ^ M) = generator v θ r a ^ M := by
  induction M with
  | zero => rw [pow_zero, pow_zero, generatorBound_minIndex h.const hr constantCoeff_one, map_one]
  | succ M ih => rw [pow_succ, norm_mul_right h hr0 hr (A.pow_mem ha M) ha, ih, pow_succ]

theorem approx_induct (hσ0 : ∀ x, ‖σ0 x‖₊ = v x) (O : ApproximatingSequence h σ0 ρ' jH) (hW0 : 0 < v W) (g : A) {δ : ℝ≥0}
    (hδ : 0 < δ) (M : ℕ) : ∃ (ys : ℕ → A ⧸ primePow h) (x : A),
      ‖σ0 g - ∑ i ∈ Finset.range M, σ0 W ^ i * jH (ys i) - σ0 (W ^ M * x)‖₊ ≤ δ ∧
        generator v θ ρ' (W ^ M * x) ≤ generator v θ ρ' g := by
  induction M with
  | zero => exact ⟨fun _ => 0, g, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨ys, x, h1, h2⟩ := ih
    have hWM : 0 < v W ^ M := pow_pos hW0 M
    obtain ⟨x', h3, h4⟩ := approx_base hσ0 O x (δ := δ / v W ^ M) (div_pos hδ hWM)
    classical
    refine ⟨Function.update ys M (Ideal.Quotient.mk (primePow h) x), x', ?_, ?_⟩
    · have hs : ∑ i ∈ Finset.range (M + 1), σ0 W ^ i * jH (Function.update ys M
          (Ideal.Quotient.mk (primePow h) x) i) = ∑ i ∈ Finset.range M, σ0 W ^ i * jH (ys i) +
            σ0 W ^ M * jH (Ideal.Quotient.mk (primePow h) x) := by
        rw [Finset.sum_range_succ, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
      have e1 : σ0 g - ∑ i ∈ Finset.range (M + 1), σ0 W ^ i * jH (Function.update ys M
          (Ideal.Quotient.mk (primePow h) x) i) - σ0 (W ^ (M + 1) * x') =
          (σ0 g - ∑ i ∈ Finset.range M, σ0 W ^ i * jH (ys i) - σ0 (W ^ M * x)) +
            σ0 W ^ M * (σ0 ((x : K) - W * x') - jH (Ideal.Quotient.mk (primePow h) x)) := by
        rw [hs]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e1]
      refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le h1 ?_)
      rw [nnnorm_mul, nnnorm_pow, hσ0]
      calc v W ^ M * ‖σ0 ((x : K) - W * x') - jH (Ideal.Quotient.mk (primePow h) x)‖₊
          ≤ v W ^ M * (δ / v W ^ M) := mul_le_mul' le_rfl h3
        _ = δ := mul_div_cancel₀ δ hWM.ne'
    · have hWA := h.WA
      rw [pow_succ, mul_assoc, norm_mul_right h O.rpos O.rle (A.pow_mem hWA M) (A.mul_mem hWA x'.2)]
      rw [norm_mul_right h O.rpos O.rle (A.pow_mem hWA M) x.2] at h2
      exact (mul_le_mul' le_rfl h4).trans h2

theorem denseRange (hσ0 : ∀ x, ‖σ0 x‖₊ = v x) (O : ApproximatingSequence h σ0 ρ' jH) (g : A) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (M : ℕ) (ys : ℕ → A ⧸ primePow h), ‖σ0 g - ∑ i ∈ Finset.range M, σ0 W ^ i * jH (ys i)‖₊ < ε := by
  have hN'pos : 0 < generator v θ ρ' W := lt_of_le_of_lt zero_le O.Wlt
  have hW0 : 0 < v W := by
    rw [pos_iff_ne_zero]; intro h0
    have hW : W = 0 := (Valuation.zero_iff v).1 h0
    rw [hW, norm_zero] at hN'pos; exact lt_irrefl _ hN'pos
  set t := v W / generator v θ ρ' W
  have ht : t < 1 := (div_lt_one hN'pos).2 O.Wlt
  have hlim : Tendsto (fun M : ℕ => t ^ M * generator v θ ρ' g) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le ht).mul_const (generator v θ ρ' g)
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨ys, x, h1, h2⟩ := approx_induct hσ0 O hW0 g (half_pos hε) M
  refine ⟨M, ys, ?_⟩
  have e1 : σ0 g - ∑ i ∈ Finset.range M, σ0 W ^ i * jH (ys i) =
      (σ0 g - ∑ i ∈ Finset.range M, σ0 W ^ i * jH (ys i) - σ0 (W ^ M * x)) + σ0 (W ^ M * x) := by ring
  rw [e1]
  refine lt_of_le_of_lt (IsUltrametricDist.nnnorm_add_le_max _ _) (max_lt (lt_of_le_of_lt h1
    (half_lt_self hε)) ?_)
  rw [hσ0, map_mul, map_pow]
  have hx := valuation_le_generatorBound h.const ((h.conv _ x.2).monotone O.rle)
  rw [norm_mul_right h O.rpos O.rle (A.pow_mem h.WA M) x.2, norm_pow_right h O.rpos O.rle h.WA] at h2
  calc v W ^ M * v (x : K) ≤ v W ^ M * generator v θ ρ' x := mul_le_mul' le_rfl hx
    _ = t ^ M * (generator v θ ρ' W ^ M * generator v θ ρ' x) := by
        rw [← mul_assoc, ← mul_pow, show t * generator v θ ρ' W = v W from div_mul_cancel₀ _ hN'pos.ne']
    _ ≤ t ^ M * generator v θ ρ' g := mul_le_mul' le_rfl h2
    _ < ε := hM

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
