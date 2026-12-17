import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.StarConfigurations
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

section
variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (r : ℝ≥0)

noncomputable def term (f : PowerSeries K) (m : ℕ) : ℝ≥0 := v (PowerSeries.coeff m f) * r ^ m

noncomputable def G (f : PowerSeries K) : ℝ≥0 := ⨆ m, term v r f m

def convexEnvelope (f : PowerSeries K) : Prop := Tendsto (term v r f) atTop (𝓝 0)

variable {v r}

theorem convexEnvelope.bddAbove {f : PowerSeries K} (h : convexEnvelope v r f) : BddAbove (Set.range (term v r f)) :=
  h.bddAbove_range

theorem le_bound {f : PowerSeries K} (h : convexEnvelope v r f) (m : ℕ) : term v r f m ≤ G v r f :=
  le_ciSup h.bddAbove m

theorem bound_le {f : PowerSeries K} {c : ℝ≥0} (h : ∀ m, term v r f m ≤ c) : G v r f ≤ c :=
  ciSup_le h

theorem convexEnvelope.exists_attains {f : PowerSeries K} (h : convexEnvelope v r f) : ∃ m, G v r f = term v r f m := by
  by_cases h0 : ∀ m, term v r f m = 0
  · exact ⟨0, le_antisymm (bound_le fun m => by rw [h0 m, h0 0]) (le_bound h 0)⟩
  push Not at h0
  obtain ⟨m0, hm0⟩ := h0
  have hpos : 0 < term v r f m0 := pos_iff_ne_zero.2 hm0
  have hev : ∀ᶠ m in atTop, term v r f m < term v r f m0 := h (Iio_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨m, -, hmax⟩ := (Finset.range (max N (m0 + 1))).exists_max_image (term v r f)
    ⟨m0, by simp⟩
  refine ⟨m, le_antisymm (bound_le fun n => ?_) (le_bound h m)⟩
  by_cases hn : n < max N (m0 + 1)
  · exact hmax n (Finset.mem_range.2 hn)
  · exact (hN n ((le_max_left _ _).trans (le_of_not_gt hn))).le.trans
      (hmax m0 (by simp))

theorem term_add_le (f g : PowerSeries K) (m : ℕ) :
    term v r (f + g) m ≤ max (term v r f m) (term v r g m) := by
  unfold term
  rw [map_add]
  rcases le_max_iff.1 (v.map_add (PowerSeries.coeff m f) (PowerSeries.coeff m g)) with h | h
  · exact (mul_le_mul' h le_rfl).trans (le_max_left _ _)
  · exact (mul_le_mul' h le_rfl).trans (le_max_right _ _)

theorem bound_add_le {f g : PowerSeries K} (hf : convexEnvelope v r f) (hg : convexEnvelope v r g) :
    G v r (f + g) ≤ max (G v r f) (G v r g) :=
  bound_le fun m => (term_add_le f g m).trans (max_le_max (le_bound hf m) (le_bound hg m))

theorem sum_le_bound {ι : Type*} (s : Finset ι) (x : ι → K) (c t : ℝ≥0)
    (h : ∀ i ∈ s, v (x i) * t ≤ c) : v (∑ i ∈ s, x i) * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => v (x i)) hs
  exact (mul_le_mul' (v.map_sum_le fun i hi => hmax i hi) le_rfl).trans (h i0 hi0)

theorem term_mul_le {f g : PowerSeries K} (hf : convexEnvelope v r f) (hg : convexEnvelope v r g) (n : ℕ) :
    term v r (f * g) n ≤ G v r f * G v r g := by
  unfold term
  rw [PowerSeries.coeff_mul]
  refine sum_le_bound _ _ _ _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n =
      term v r f p.1 * term v r g p.2 := by
    unfold term; rw [map_mul, ← hp, pow_add]; ring
  rw [e]; exact mul_le_mul' (le_bound hf _) (le_bound hg _)

theorem bound_mul_le {f g : PowerSeries K} (hf : convexEnvelope v r f) (hg : convexEnvelope v r g) :
    G v r (f * g) ≤ G v r f * G v r g := bound_le (term_mul_le hf hg)

theorem term_zero (f : PowerSeries K) : term v r f 0 = v (PowerSeries.coeff 0 f) := by
  simp [term]

theorem bound_mono_radius {f : PowerSeries K} {r' : ℝ≥0} (hr : r' ≤ r) (m : ℕ) : term v r' f m ≤ term v r f m :=
  mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hr m)

theorem convexEnvelope.monotone {f : PowerSeries K} {r' : ℝ≥0} (h : convexEnvelope v r f) (hr : r' ≤ r) : convexEnvelope v r' f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun m => bound_mono_radius hr m)

end

section
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {r : ℝ≥0}

theorem term_eq_monomial (f g : PowerSeries K) {n : ℕ} (p : ℕ × ℕ) (hp : p.1 + p.2 = n) :
    v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n = term v r f p.1 * term v r g p.2 := by
  unfold term; rw [map_mul, ← hp, pow_add]; ring

theorem le_bound_mul {f g : PowerSeries K} (hf : convexEnvelope v r f) (hg : convexEnvelope v r g) (hfg : convexEnvelope v r (f * g))
    (hr : 0 < r) : G v r f * G v r g ≤ G v r (f * g) := by
  by_cases hF : G v r f = 0
  · simp [hF]
  by_cases hG : G v r g = 0
  · simp [hG]
  have hFp : 0 < G v r f := pos_iff_ne_zero.2 hF
  have hGp : 0 < G v r g := pos_iff_ne_zero.2 hG
  have ef : ∃ m, term v r f m = G v r f := hf.exists_attains.imp fun _ h => h.symm
  have eg : ∃ m, term v r g m = G v r g := hg.exists_attains.imp fun _ h => h.symm
  classical
  set i0 := Nat.find ef with hi0d
  set j0 := Nat.find eg with hj0d
  have hi0 : term v r f i0 = G v r f := Nat.find_spec ef
  have hj0 : term v r g j0 = G v r g := Nat.find_spec eg
  have hlti : ∀ i < i0, term v r f i < G v r f := fun i hi =>
    lt_of_le_of_ne (le_bound hf i) (Nat.find_min ef hi)
  have hltj : ∀ j < j0, term v r g j < G v r g := fun j hj =>
    lt_of_le_of_ne (le_bound hg j) (Nat.find_min eg hj)
  refine le_trans ?_ (le_bound hfg (i0 + j0))
  have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
  have hLeadTerm : v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) * r ^ (i0 + j0) =
      G v r f * G v r g := by
    rw [term_eq_monomial f g (i0, j0) rfl, hi0, hj0]
  have hLeadCoeffNeZero : v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hLeadTerm; exact (mul_pos hFp hGp).ne' hLeadTerm.symm
  have hrest : ∀ p : ℕ × ℕ, p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0) →
      v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) <
        v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hlt : term v r f p.1 * term v r g p.2 < G v r f * G v r g := by
      rcases lt_trichotomy p.1 i0 with h | h | h
      · calc term v r f p.1 * term v r g p.2 ≤ term v r f p.1 * G v r g := mul_le_mul' le_rfl (le_bound hg _)
          _ < G v r f * G v r g := mul_lt_mul_of_pos_right (hlti _ h) hGp
      · exfalso; apply hne; ext
        · exact h
        · simp only; omega
      · have h2 : p.2 < j0 := by omega
        calc term v r f p.1 * term v r g p.2 ≤ G v r f * term v r g p.2 := mul_le_mul' (le_bound hf _) le_rfl
          _ < G v r f * G v r g := mul_lt_mul_of_pos_left (hltj _ h2) hFp
    rw [← term_eq_monomial f g p hp, ← hLeadTerm] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le
  have hsum : v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) <
        v (PowerSeries.coeff i0 f * PowerSeries.coeff j0 g) := v.map_sum_lt hLeadCoeffNeZero hrest
  unfold term
  rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem, v.map_add_eq_of_lt_left hsum]
  exact hLeadTerm.ge

theorem bound_mul {f g : PowerSeries K} (hf : convexEnvelope v r f) (hg : convexEnvelope v r g) (hfg : convexEnvelope v r (f * g))
    (hr : 0 < r) : G v r (f * g) = G v r f * G v r g :=
  le_antisymm (bound_mul_le hf hg) (le_bound_mul hf hg hfg hr)

theorem valuation_zero_le_bound {f : PowerSeries K} (hf : convexEnvelope v r f) : v (PowerSeries.coeff 0 f) ≤ G v r f := by
  rw [← term_zero (r := r)]; exact le_bound hf 0

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
