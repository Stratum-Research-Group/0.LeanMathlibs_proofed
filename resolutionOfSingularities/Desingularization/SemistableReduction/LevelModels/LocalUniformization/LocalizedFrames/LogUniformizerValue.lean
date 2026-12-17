import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames
universe u

theorem exists_ne_valuation_eq_of_sum_eq_zero {S ι : Type*} [CommRing S] (v : Valuation S NNReal) (s : Finset ι) (T : ι → S) (hs : s.Nonempty)
    (h0 : ∀ d ∈ s, v (T d) ≠ 0) (hsum : ∑ d ∈ s, T d = 0) : ∃ d ∈ s, ∃ d' ∈ s, d ≠ d' ∧ v (T d) = v (T d') := by
  classical
  by_contra h
  push Not at h
  obtain ⟨d, hd, hmax⟩ := s.exists_max_image (fun d => v (T d)) hs
  have e : v (∑ d ∈ s, T d) = v (T d) := by
    refine v.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    exact lt_of_le_of_ne (hmax d' hd'.1) (h d' hd'.1 d hd hd'.2)
  rw [hsum, map_zero] at e
  exact h0 d hd e.symm

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def logUniformizerValue : ℝ := Real.log ((vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) : NNReal) : ℝ)

theorem base_valuation_pos {a : k} (ha : a ≠ 0) : 0 < ((vk a : NNReal) : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 ha))

theorem logUniformizerValue_neg : logUniformizerValue vk < 0 :=
  Real.log_neg (base_valuation_pos vk (DiscretelyValuedBaseSubfield.ne (vk := vk))) (by exact_mod_cast DiscretelyValuedBaseSubfield.lt (vk := vk))

theorem exists_eq_uniformizer_pow_of_mem_baseSubfield (N : ℕ) : ∀ x ∈ DiscretelyValuedBaseSubfield.E₀ vk, x ≠ 0 → vk x ≤ 1 → vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N < vk x →
    ∃ m : ℕ, vk x = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ m := by
  induction N with
  | zero =>
    intro x _ _ h1 h2
    rw [pow_zero] at h2
    exact absurd h2 (not_lt.2 h1)
  | succ N ih =>
    intro x hx hx0 h1 h2
    rcases lt_or_eq_of_le h1 with h | h
    · obtain ⟨y, hy, hy1, rfl⟩ := DiscretelyValuedBaseSubfield.unif x hx h
      have hy0 : y ≠ 0 := fun e => hx0 (by rw [e, mul_zero])
      rw [map_mul, pow_succ'] at h2
      obtain ⟨m, hm⟩ := ih y hy hy0 hy1 (lt_of_mul_lt_mul_left' h2)
      exact ⟨m + 1, by rw [map_mul, hm, pow_succ']⟩
    · exact ⟨0, by rw [h, pow_zero]⟩

theorem exists_int_log_eq_of_mem_baseSubfield_of_le_one (x : k) (hx : x ∈ DiscretelyValuedBaseSubfield.E₀ vk) (hx0 : x ≠ 0) (h1 : vk x ≤ 1) :
    ∃ m : ℤ, Real.log ((vk x : NNReal) : ℝ) = m * logUniformizerValue vk := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hx0)) (DiscretelyValuedBaseSubfield.lt (vk := vk))
  obtain ⟨m, hm⟩ := exists_eq_uniformizer_pow_of_mem_baseSubfield vk N x hx hx0 h1 hN
  exact ⟨m, by rw [hm, NNReal.coe_pow, Real.log_pow, logUniformizerValue, Int.cast_natCast]⟩

theorem exists_int_log_eq_of_mem_baseSubfield (x : k) (hx : x ∈ DiscretelyValuedBaseSubfield.E₀ vk) (hx0 : x ≠ 0) :
    ∃ m : ℤ, Real.log ((vk x : NNReal) : ℝ) = m * logUniformizerValue vk := by
  rcases le_total (vk x) 1 with h | h
  · exact exists_int_log_eq_of_mem_baseSubfield_of_le_one vk x hx hx0 h
  · obtain ⟨m, hm⟩ := exists_int_log_eq_of_mem_baseSubfield_of_le_one vk x⁻¹ (inv_mem hx) (inv_ne_zero hx0) (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    refine ⟨-m, ?_⟩
    rw [map_inv₀, NNReal.coe_inv, Real.log_inv] at hm
    rw [Int.cast_neg, neg_mul, ← hm, neg_neg]

theorem exists_rat_log_eq_mul_logUniformizerValue (a : k) (ha : a ≠ 0) : ∃ q : ℚ, Real.log ((vk a : NNReal) : ℝ) = q * logUniformizerValue vk := by
  obtain ⟨P, hP0, hPa⟩ := DiscretelyValuedBaseSubfield.alg (vk := vk) a
  let T : ℕ → k := fun i => ((P.coeff i : DiscretelyValuedBaseSubfield.E₀ vk) : k) * a ^ i
  have hc0 : ∀ i ∈ P.support, ((P.coeff i : DiscretelyValuedBaseSubfield.E₀ vk) : k) ≠ 0 := fun i hi e =>
    Polynomial.mem_support_iff.1 hi (Subtype.ext e)
  have hT0 : ∀ i ∈ P.support, vk (T i) ≠ 0 := fun i hi =>
    (Valuation.ne_zero_iff vk).2 (mul_ne_zero (hc0 i hi) (pow_ne_zero _ ha))
  have hsum : ∑ i ∈ P.support, T i = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hPa
    exact hPa
  obtain ⟨i, hi, j, hj, hij, e⟩ := exists_ne_valuation_eq_of_sum_eq_zero vk P.support T (Polynomial.support_nonempty.2 hP0) hT0 hsum
  obtain ⟨m, hm⟩ := exists_int_log_eq_of_mem_baseSubfield vk _ (P.coeff i).2 (hc0 i hi)
  obtain ⟨m', hm'⟩ := exists_int_log_eq_of_mem_baseSubfield vk _ (P.coeff j).2 (hc0 j hj)
  have hl : ∀ i ∈ P.support, Real.log ((vk (T i) : NNReal) : ℝ) =
      Real.log ((vk ((P.coeff i : DiscretelyValuedBaseSubfield.E₀ vk) : k) : NNReal) : ℝ) + i * Real.log ((vk a : NNReal) : ℝ) := fun i hi => by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, Real.log_mul (base_valuation_pos vk (hc0 i hi)).ne'
      (pow_pos (base_valuation_pos vk ha) _).ne', Real.log_pow]
  have e' := hl i hi
  rw [e, hl j hj, hm, hm'] at e'
  have hne : ((i : ℝ) - j) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hij)
  refine ⟨((m' : ℚ) - m) / ((i : ℚ) - j), ?_⟩
  push_cast
  field_simp
  linarith
end

theorem le_add_one_of_linearIndependent_cons {r t : ℕ} (x : Fin r → ℝ) (γ : ℝ) (hγ : γ ≠ 0) (hli : LinearIndependent ℚ x)
    (hC : ∀ (s : ℕ) (e : Fin s → Fin r), LinearIndependent ℚ (Fin.cons γ (x ∘ e) : Fin (s + 1) → ℝ) → s ≤ t) :
    r ≤ t + 1 := by
  by_cases hγs : γ ∈ Submodule.span ℚ (Set.range x)
  · cases r with
    | zero => omega
    | succ r' =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hγs
      have h0 : ∃ l0, c l0 ≠ 0 := by
        by_contra h
        push Not at h
        apply hγ
        rw [← hc]
        simp [h]
      obtain ⟨l0, hl0⟩ := h0
      have hy : LinearIndependent ℚ (x ∘ l0.succAbove) := hli.comp _ Fin.succAbove_right_injective
      have hn : γ ∉ Submodule.span ℚ (Set.range (x ∘ l0.succAbove)) := by
        intro h
        obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
        have h2 := Fintype.linearIndependent_iff.1 hli (fun l => c l - (l0.insertNth (0 : ℚ) c' : Fin (r' + 1) → ℚ) l) (by
          simp only [sub_smul, Finset.sum_sub_distrib]
          rw [hc, Fin.sum_univ_succAbove _ l0]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_smul, zero_add]
          rw [← hc']
          simp) l0
        simp only [Fin.insertNth_apply_same, sub_zero] at h2
        exact hl0 h2
      have := hC r' l0.succAbove (linearIndependent_finCons.2 ⟨hy, hn⟩)
      omega
  · have := hC r id (linearIndependent_finCons.2 ⟨hli, hγs⟩)
    omega

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames
