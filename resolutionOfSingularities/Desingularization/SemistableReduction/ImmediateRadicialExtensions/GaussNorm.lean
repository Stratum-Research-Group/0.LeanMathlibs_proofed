import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassDivisorDefs

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (r : ℝ≥0)

noncomputable def gaussNormTerm (f : PowerSeries K) (m : ℕ) : ℝ≥0 := v (PowerSeries.coeff m f) * r ^ m

noncomputable def gaussNorm (f : PowerSeries K) : ℝ≥0 := ⨆ m, gaussNormTerm v r f m

def ConvergesOnClosedBall (f : PowerSeries K) : Prop := Tendsto (gaussNormTerm v r f) atTop (𝓝 0)

variable {v r}

theorem ConvergesOnClosedBall.bddAbove_range_gaussNormTerm {f : PowerSeries K} (h : ConvergesOnClosedBall v r f) : BddAbove (Set.range (gaussNormTerm v r f)) :=
  h.bddAbove_range

theorem gaussNormTerm_le_gaussNorm {f : PowerSeries K} (h : ConvergesOnClosedBall v r f) (m : ℕ) : gaussNormTerm v r f m ≤ gaussNorm v r f :=
  le_ciSup h.bddAbove_range_gaussNormTerm m

theorem gaussNorm_le_of_forall_gaussNormTerm_le {f : PowerSeries K} {c : ℝ≥0} (h : ∀ m, gaussNormTerm v r f m ≤ c) : gaussNorm v r f ≤ c :=
  ciSup_le h

theorem ConvergesOnClosedBall.exists_gaussNorm_eq_gaussNormTerm {f : PowerSeries K} (h : ConvergesOnClosedBall v r f) : ∃ m, gaussNorm v r f = gaussNormTerm v r f m := by
  by_cases h0 : ∀ m, gaussNormTerm v r f m = 0
  · exact ⟨0, le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun m => by rw [h0 m, h0 0]) (gaussNormTerm_le_gaussNorm h 0)⟩
  push Not at h0
  obtain ⟨m0, hm0⟩ := h0
  have hpos : 0 < gaussNormTerm v r f m0 := pos_iff_ne_zero.2 hm0
  have hev : ∀ᶠ m in atTop, gaussNormTerm v r f m < gaussNormTerm v r f m0 := h (Iio_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨m, -, hmax⟩ := (Finset.range (max N (m0 + 1))).exists_max_image (gaussNormTerm v r f)
    ⟨m0, by simp⟩
  refine ⟨m, le_antisymm (gaussNorm_le_of_forall_gaussNormTerm_le fun n => ?_) (gaussNormTerm_le_gaussNorm h m)⟩
  by_cases hn : n < max N (m0 + 1)
  · exact hmax n (Finset.mem_range.2 hn)
  · exact (hN n ((le_max_left _ _).trans (le_of_not_gt hn))).le.trans
      (hmax m0 (by simp))

theorem gaussNormTerm_add_le_max (f g : PowerSeries K) (m : ℕ) :
    gaussNormTerm v r (f + g) m ≤ max (gaussNormTerm v r f m) (gaussNormTerm v r g m) := by
  unfold gaussNormTerm
  rw [map_add]
  rcases le_max_iff.1 (v.map_add (PowerSeries.coeff m f) (PowerSeries.coeff m g)) with h | h
  · exact (mul_le_mul' h le_rfl).trans (le_max_left _ _)
  · exact (mul_le_mul' h le_rfl).trans (le_max_right _ _)

theorem gaussNorm_add_le_max {f g : PowerSeries K} (hf : ConvergesOnClosedBall v r f) (hg : ConvergesOnClosedBall v r g) :
    gaussNorm v r (f + g) ≤ max (gaussNorm v r f) (gaussNorm v r g) :=
  gaussNorm_le_of_forall_gaussNormTerm_le fun m => (gaussNormTerm_add_le_max f g m).trans (max_le_max (gaussNormTerm_le_gaussNorm hf m) (gaussNormTerm_le_gaussNorm hg m))

theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (x : ι → K) (c t : ℝ≥0)
    (h : ∀ i ∈ s, v (x i) * t ≤ c) : v (∑ i ∈ s, x i) * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => v (x i)) hs
  exact (mul_le_mul' (v.map_sum_le fun i hi => hmax i hi) le_rfl).trans (h i0 hi0)

theorem gaussNormTerm_mul_le_gaussNorm_mul {f g : PowerSeries K} (hf : ConvergesOnClosedBall v r f) (hg : ConvergesOnClosedBall v r g) (n : ℕ) :
    gaussNormTerm v r (f * g) n ≤ gaussNorm v r f * gaussNorm v r g := by
  unfold gaussNormTerm
  rw [PowerSeries.coeff_mul]
  refine valuation_sum_mul_le _ _ _ _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n =
      gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 := by
    unfold gaussNormTerm; rw [map_mul, ← hp, pow_add]; ring
  rw [e]; exact mul_le_mul' (gaussNormTerm_le_gaussNorm hf _) (gaussNormTerm_le_gaussNorm hg _)

theorem gaussNorm_mul_le {f g : PowerSeries K} (hf : ConvergesOnClosedBall v r f) (hg : ConvergesOnClosedBall v r g) :
    gaussNorm v r (f * g) ≤ gaussNorm v r f * gaussNorm v r g := gaussNorm_le_of_forall_gaussNormTerm_le (gaussNormTerm_mul_le_gaussNorm_mul hf hg)

theorem gaussNormTerm_zero (f : PowerSeries K) : gaussNormTerm v r f 0 = v (PowerSeries.coeff 0 f) := by
  simp [gaussNormTerm]

theorem gaussNormTerm_le_of_radius_le {f : PowerSeries K} {r' : ℝ≥0} (hr : r' ≤ r) (m : ℕ) : gaussNormTerm v r' f m ≤ gaussNormTerm v r f m :=
  mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hr m)

theorem ConvergesOnClosedBall.mono {f : PowerSeries K} {r' : ℝ≥0} (h : ConvergesOnClosedBall v r f) (hr : r' ≤ r) : ConvergesOnClosedBall v r' f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun m => gaussNormTerm_le_of_radius_le hr m)

end

section
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {r : ℝ≥0}

theorem valuation_coeff_mul_coeff_mul_pow_eq (f g : PowerSeries K) {n : ℕ} (p : ℕ × ℕ) (hp : p.1 + p.2 = n) :
    v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n = gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 := by
  unfold gaussNormTerm; rw [map_mul, ← hp, pow_add]; ring

theorem le_gaussNorm_mul {f g : PowerSeries K} (hf : ConvergesOnClosedBall v r f) (hg : ConvergesOnClosedBall v r g) (hfg : ConvergesOnClosedBall v r (f * g))
    (hr : 0 < r) : gaussNorm v r f * gaussNorm v r g ≤ gaussNorm v r (f * g) := by
  by_cases hF : gaussNorm v r f = 0
  · simp [hF]
  by_cases hG : gaussNorm v r g = 0
  · simp [hG]
  have hFp : 0 < gaussNorm v r f := pos_iff_ne_zero.2 hF
  have hGp : 0 < gaussNorm v r g := pos_iff_ne_zero.2 hG
  have ef : ∃ m, gaussNormTerm v r f m = gaussNorm v r f := hf.exists_gaussNorm_eq_gaussNormTerm.imp fun _ h => h.symm
  have eg : ∃ m, gaussNormTerm v r g m = gaussNorm v r g := hg.exists_gaussNorm_eq_gaussNormTerm.imp fun _ h => h.symm
  classical
  set i0 := Nat.find ef with hi0d
  set j0 := Nat.find eg with hj0d
  have hi0 : gaussNormTerm v r f i0 = gaussNorm v r f := Nat.find_spec ef
  have hj0 : gaussNormTerm v r g j0 = gaussNorm v r g := Nat.find_spec eg
  have hlti : ∀ i < i0, gaussNormTerm v r f i < gaussNorm v r f := fun i hi =>
    lt_of_le_of_ne (gaussNormTerm_le_gaussNorm hf i) (Nat.find_min ef hi)
  have hltj : ∀ j < j0, gaussNormTerm v r g j < gaussNorm v r g := fun j hj =>
    lt_of_le_of_ne (gaussNormTerm_le_gaussNorm hg j) (Nat.find_min eg hj)
  refine le_trans ?_ (gaussNormTerm_le_gaussNorm hfg (i0 + j0))
  have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
  have hLeadingTermEq : v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) * r ^ (i0 + j0) =
      gaussNorm v r f * gaussNorm v r g := by
    rw [valuation_coeff_mul_coeff_mul_pow_eq f g (i0, j0) rfl, hi0, hj0]
  have hLeadingTermNeZero : v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hLeadingTermEq; exact (mul_pos hFp hGp).ne' hLeadingTermEq.symm
  have hrest : ∀ p : ℕ × ℕ, p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0) →
      v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) <
        v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hlt : gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 < gaussNorm v r f * gaussNorm v r g := by
      rcases lt_trichotomy p.1 i0 with h | h | h
      · calc gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 ≤ gaussNormTerm v r f p.1 * gaussNorm v r g := mul_le_mul' le_rfl (gaussNormTerm_le_gaussNorm hg _)
          _ < gaussNorm v r f * gaussNorm v r g := mul_lt_mul_of_pos_right (hlti _ h) hGp
      · exfalso; apply hne; ext
        · exact h
        · simp only; omega
      · have h2 : p.2 < j0 := by omega
        calc gaussNormTerm v r f p.1 * gaussNormTerm v r g p.2 ≤ gaussNorm v r f * gaussNormTerm v r g p.2 := mul_le_mul' (gaussNormTerm_le_gaussNorm hf _) le_rfl
          _ < gaussNorm v r f * gaussNorm v r g := mul_lt_mul_of_pos_left (hltj _ h2) hFp
    rw [← valuation_coeff_mul_coeff_mul_pow_eq f g p hp, ← hLeadingTermEq] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le
  have hsum : v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) <
        v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) := v.map_sum_lt hLeadingTermNeZero hrest
  unfold gaussNormTerm
  rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem, v.map_add_eq_of_lt_left hsum]
  exact hLeadingTermEq.ge

theorem gaussNorm_mul_of_convergesOnClosedBall {f g : PowerSeries K} (hf : ConvergesOnClosedBall v r f) (hg : ConvergesOnClosedBall v r g) (hfg : ConvergesOnClosedBall v r (f * g))
    (hr : 0 < r) : gaussNorm v r (f * g) = gaussNorm v r f * gaussNorm v r g :=
  le_antisymm (gaussNorm_mul_le hf hg) (le_gaussNorm_mul hf hg hfg hr)

theorem valuation_constantCoeff_le_gaussNorm {f : PowerSeries K} (hf : ConvergesOnClosedBall v r f) : v (PowerSeries.coeff 0 f) ≤ gaussNorm v r f := by
  rw [← gaussNormTerm_zero (r := r)]; exact gaussNormTerm_le_gaussNorm hf 0

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
