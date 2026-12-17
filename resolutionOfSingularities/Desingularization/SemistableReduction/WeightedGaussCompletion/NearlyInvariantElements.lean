import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.WeightedGaussCompletion.RelationsOfAdjoinedRoot
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

def IsNearlyInvariant (γ : F ≃+* F) (y : F) : Prop := y = 0 ∨ ‖γ y - y‖ < ‖y‖

theorem isNearlyInvariant_mul {γ : F ≃+* F} (hγ : ∀ x, ‖γ x‖ = ‖x‖) {a b : F} (ha : IsNearlyInvariant γ a) (hb : IsNearlyInvariant γ b) :
    IsNearlyInvariant γ (a * b) := by
  rcases ha with rfl | ha; · left; ring
  rcases hb with rfl | hb; · left; ring
  right
  rw [map_mul, show γ a * γ b - a * b = (γ a - a) * γ b + a * (γ b - b) by ring, norm_mul]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hγ]; exact mul_lt_mul_of_pos_right ha (norm_pos_iff.2 (by rintro rfl; simp at hb))
  · rw [norm_mul]; exact mul_lt_mul_of_pos_left hb (norm_pos_iff.2 (by rintro rfl; simp at ha))

theorem isNearlyInvariant_inv {γ : F ≃+* F} (hγ : ∀ x, ‖γ x‖ = ‖x‖) {a : F} (ha : IsNearlyInvariant γ a) : IsNearlyInvariant γ a⁻¹ := by
  rcases ha with rfl | ha; · left; simp
  right
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hga0 : γ a ≠ 0 := by rw [Ne, map_eq_zero]; exact ha0
  rw [map_inv₀, show (γ a)⁻¹ - a⁻¹ = (a - γ a) * (γ a)⁻¹ * a⁻¹ by field_simp, norm_mul, norm_mul,
    norm_inv, norm_inv, hγ, norm_sub_rev]
  calc ‖γ a - a‖ * ‖a‖⁻¹ * ‖a‖⁻¹ < ‖a‖ * ‖a‖⁻¹ * ‖a‖⁻¹ := by
        have : 0 < ‖a‖⁻¹ := inv_pos.2 (norm_pos_iff.2 ha0)
        gcongr
    _ = ‖a‖⁻¹ := by field_simp

theorem isNearlyInvariant_eval {γ : F ≃+* F} (hγ : ∀ x, ‖γ x‖ = ‖x‖) {e : ℕ} (s : Fin e → F) (hs : ∀ i, γ (s i) = s i)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) (P' : Subfield F) (hP : ∀ c ∈ P', IsNearlyInvariant γ c)
    (hG : ∀ G : MvPolynomial (Fin e) F, (∀ I, G.coeff I ∈ P') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (G : MvPolynomial (Fin e) F) (hGP : ∀ I, G.coeff I ∈ P') : IsNearlyInvariant γ (MvPolynomial.eval s G) := by
  classical
  by_cases h0 : MvPolynomial.eval s G = 0
  · left; exact h0
  right
  have hγe : ∀ G : MvPolynomial (Fin e) F,
      γ (MvPolynomial.eval s G) = MvPolynomial.eval s (MvPolynomial.map (γ : F →+* F) G) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.eval_X, MvPolynomial.map_X, hs]
  replace hγe := hγe G
  rw [hγe, ← map_sub, MvPolynomial.eval_eq]
  have hsupp : (MvPolynomial.map (γ : F →+* F) G - G).support.Nonempty ∨
      MvPolynomial.map (γ : F →+* F) G - G = 0 := by
    rcases Finset.eq_empty_or_nonempty (MvPolynomial.map (γ : F →+* F) G - G).support with h | h
    · right; exact MvPolynomial.support_eq_empty.1 h
    · left; exact h
  rcases hsupp with hne | hz
  · obtain ⟨I₀, hI₀, hmax⟩ := Finset.exists_max_image _
      (fun I => ‖(MvPolynomial.map (γ : F →+* F) G - G).coeff I * ∏ i ∈ I.support, s i ^ I i‖) hne
    refine lt_of_le_of_lt (norm_sum_le_of_norm_le _ _ (norm_nonneg _) hmax) ?_
    rw [norm_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_map]
    have hc : G.coeff I₀ ≠ 0 := by
      intro hc; apply (MvPolynomial.mem_support_iff.1 hI₀)
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, hc, map_zero, sub_zero]
    rcases hP _ (hGP I₀) with h | h
    · exact absurd h hc
    calc ‖(γ : F →+* F) (G.coeff I₀) - G.coeff I₀‖ * ‖∏ i ∈ I₀.support, s i ^ I₀ i‖
        ≤ ‖(γ : F →+* F) (G.coeff I₀) - G.coeff I₀‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
            fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)
      _ < ‖G.coeff I₀‖ := by rw [mul_one]; exact h
      _ ≤ ‖MvPolynomial.eval s G‖ := hG G hGP I₀
  · rw [hz]; simp only [MvPolynomial.support_zero, Finset.sum_empty, norm_zero]
    exact norm_pos_iff.2 h0

theorem exists_mvPolynomial_eval_eq_of_mem_closure {e : ℕ} (s : Fin e → F) (P' : Subfield F) {y : F}
    (hy : y ∈ Subring.closure ((P' : Set F) ∪ Set.range s)) :
    ∃ G : MvPolynomial (Fin e) F, (∀ I, G.coeff I ∈ P') ∧ MvPolynomial.eval s G = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C x, fun I => by rw [MvPolynomial.coeff_C]; split_ifs; exacts [hx, P'.zero_mem],
        by simp⟩
    · exact ⟨MvPolynomial.X i, fun I => by
        rw [MvPolynomial.coeff_X']; split_ifs; exacts [P'.one_mem, P'.zero_mem], by simp⟩
  | zero => exact ⟨0, fun I => by simp [P'.zero_mem], by simp⟩
  | one => exact ⟨1, fun I => by rw [MvPolynomial.coeff_one]; split_ifs; exacts [P'.one_mem, P'.zero_mem],
      by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx; obtain ⟨G', hG', rfl⟩ := hy
    exact ⟨G + G', fun I => by rw [MvPolynomial.coeff_add_apply]; exact P'.add_mem (hG I) (hG' I), by simp⟩
  | neg x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨-G, fun I => by rw [MvPolynomial.coeff_neg]; exact P'.neg_mem (hG I), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx; obtain ⟨G', hG', rfl⟩ := hy
    exact ⟨G * G', fun I => by
      rw [MvPolynomial.coeff_mul]; exact P'.sum_mem fun x _ => P'.mul_mem (hG _) (hG' _), by simp⟩

theorem isNearlyInvariant_of_mem_closure {γ : F ≃+* F} (hγ : ∀ x, ‖γ x‖ = ‖x‖) {e : ℕ} (s : Fin e → F)
    (hs : ∀ i, γ (s i) = s i) (hs1 : ∀ i, ‖s i‖ ≤ 1) (P' : Subfield F) (hP : ∀ c ∈ P', IsNearlyInvariant γ c)
    (hG : ∀ G : MvPolynomial (Fin e) F, (∀ I, G.coeff I ∈ P') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖) :
    ∀ y ∈ Subfield.closure ((P' : Set F) ∪ Set.range s), IsNearlyInvariant γ y := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨G, hGP, rfl⟩ := exists_mvPolynomial_eval_eq_of_mem_closure s P' ha
  obtain ⟨G', hGP', rfl⟩ := exists_mvPolynomial_eval_eq_of_mem_closure s P' hb
  rw [div_eq_mul_inv]
  exact isNearlyInvariant_mul hγ (isNearlyInvariant_eval hγ s hs hs1 P' hP hG G hGP)
    (isNearlyInvariant_inv hγ (isNearlyInvariant_eval hγ s hs hs1 P' hP hG G' hGP'))

theorem map_mem_closure_union_range {γ : F ≃+* F} {e : ℕ} (s : Fin e → F) (hs : ∀ i, γ (s i) = s i)
    (P' : Subfield F) (hP : ∀ c ∈ P', γ c ∈ P') :
    ∀ y ∈ Subfield.closure ((P' : Set F) ∪ Set.range s),
      γ y ∈ Subfield.closure ((P' : Set F) ∪ Set.range s) := by
  intro y hy
  have : Subfield.closure ((P' : Set F) ∪ Set.range s) ≤
      (Subfield.closure ((P' : Set F) ∪ Set.range s)).comap (γ : F →+* F) := by
    refine Subfield.closure_le.2 fun t ht => ?_
    rcases ht with ht | ⟨i, rfl⟩
    · exact Subfield.subset_closure (Or.inl (hP t ht))
    · show γ (s i) ∈ Subfield.closure ((P' : Set F) ∪ Set.range s)
      rw [hs]; exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  exact this hy

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
