import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace PowerSpanApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

theorem norm_add_le_max (x y : M) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem norm_sub_le_max (x y : M) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

def integerRing (E : Subfield M) : Subring M where
  carrier := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨E.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨E.one_mem, by rw [norm_one]⟩
  add_mem' {a b} ha hb := ⟨E.add_mem ha.1 hb.1, (norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨E.zero_mem, by rw [norm_zero]; exact zero_le_one⟩
  neg_mem' {a} ha := ⟨E.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def HasSmallCoeffsIn (E : Subfield M) (δ : ℝ) (f : M[X]) : Prop := ∀ i, f.coeff i ∈ E ∧ ‖f.coeff i‖ ≤ δ

variable {E : Subfield M}

theorem hasSmallCoeffsIn_one_iff_mem_lifts {f : M[X]} : HasSmallCoeffsIn E 1 f ↔ f ∈ lifts (integerRing E).subtype := by
  rw [lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩; rw [← hx]; exact x.2

theorem exists_map_subtype_eq_of_coeff_mem (A : Subring M) {f : M[X]} (h : ∀ i, f.coeff i ∈ A) :
    ∃ f₀ : A[X], f₀.map A.subtype = f := by
  have hc : (↑f.coeffs : Set M) ⊆ A := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact h n
  exact ⟨f.toSubring A hc, map_toSubring _ _ hc⟩

theorem norm_eval_le {δ : ℝ} (hδ : 0 ≤ δ) {θ : M} (hθ : ‖θ‖ ≤ 1) {f : M[X]}
    (hf : ∀ i, ‖f.coeff i‖ ≤ δ) : ‖f.eval θ‖ ≤ δ := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun i _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖f.coeff i‖ * ‖θ‖ ^ i ≤ δ * 1 :=
        mul_le_mul (hf i) (pow_le_one₀ (norm_nonneg _) hθ) (by positivity) hδ
    _ = δ := mul_one δ

theorem HasSmallCoeffsIn.norm_eval_le {δ : ℝ} (hδ : 0 ≤ δ) {θ : M} (hθ : ‖θ‖ ≤ 1) {f : M[X]} (hf : HasSmallCoeffsIn E δ f) :
    ‖f.eval θ‖ ≤ δ := Desingularization.SemistableReduction.AlgClosedValuedFields.PowerSpanApproximation.norm_eval_le hδ hθ fun i => (hf i).2

theorem HasSmallCoeffsIn.mono {δ δ' : ℝ} (h : δ ≤ δ') {f : M[X]} (hf : HasSmallCoeffsIn E δ f) : HasSmallCoeffsIn E δ' f :=
  fun i => ⟨(hf i).1, (hf i).2.trans h⟩

theorem hasSmallCoeffsIn_zero {δ : ℝ} (hδ : 0 ≤ δ) : HasSmallCoeffsIn E δ (0 : M[X]) := fun i => by
  simp only [coeff_zero, norm_zero]; exact ⟨E.zero_mem, hδ⟩

theorem HasSmallCoeffsIn.add {δ : ℝ} {f g : M[X]} (hf : HasSmallCoeffsIn E δ f) (hg : HasSmallCoeffsIn E δ g) : HasSmallCoeffsIn E δ (f + g) :=
  fun i => by
    rw [coeff_add]
    exact ⟨E.add_mem (hf i).1 (hg i).1, (norm_add_le_max _ _).trans (max_le (hf i).2 (hg i).2)⟩

theorem hasSmallCoeffsIn_C {δ : ℝ} (hδ : 0 ≤ δ) {a : M} (ha : a ∈ E) (ha1 : ‖a‖ ≤ δ) : HasSmallCoeffsIn E δ (C a) :=
  fun i => by
    rw [coeff_C]
    split_ifs
    · exact ⟨ha, ha1⟩
    · simp only [norm_zero]; exact ⟨E.zero_mem, hδ⟩

theorem HasSmallCoeffsIn.mul {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) {f g : M[X]} (hf : HasSmallCoeffsIn E δ₁ f)
    (hg : HasSmallCoeffsIn E δ₂ g) : HasSmallCoeffsIn E (δ₁ * δ₂) (f * g) := fun n => by
  rw [coeff_mul]
  refine ⟨E.sum_mem fun x _ => E.mul_mem (hf _).1 (hg _).1, ?_⟩
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h₁ h₂) fun x _ => ?_
  rw [norm_mul]; exact mul_le_mul (hf _).2 (hg _).2 (norm_nonneg _) h₁

theorem HasSmallCoeffsIn.derivative {δ : ℝ} {f : M[X]} (hf : HasSmallCoeffsIn E δ f) : HasSmallCoeffsIn E δ (Polynomial.derivative f) :=
  fun n => by
    rw [coeff_derivative]
    have h1 : ((n : M) + 1) = ((n + 1 : ℕ) : M) := by push_cast; rfl
    refine ⟨E.mul_mem (hf _).1 (by rw [h1]; exact natCast_mem E _), ?_⟩
    rw [norm_mul, h1]
    have := IsUltrametricDist.norm_natCast_le_one M (n + 1)
    have h0 : 0 ≤ ‖f.coeff (n + 1)‖ := norm_nonneg _
    calc ‖f.coeff (n + 1)‖ * ‖((n + 1 : ℕ) : M)‖ ≤ ‖f.coeff (n + 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left this h0
      _ ≤ δ := by rw [mul_one]; exact (hf _).2

theorem HasSmallCoeffsIn.nonneg {δ : ℝ} {f : M[X]} (hf : HasSmallCoeffsIn E δ f) : 0 ≤ δ := (norm_nonneg _).trans (hf 0).2

theorem hasSmallCoeffsIn_one_divByMonic_and_modByMonic {f q : M[X]} (hq : q.Monic) (hq1 : HasSmallCoeffsIn E 1 q) (hf : HasSmallCoeffsIn E 1 f) :
    HasSmallCoeffsIn E 1 (f /ₘ q) ∧ HasSmallCoeffsIn E 1 (f %ₘ q) := by
  obtain ⟨f₀, rfl⟩ := exists_map_subtype_eq_of_coeff_mem (integerRing E) (fun i => hf i)
  obtain ⟨q₀, rfl⟩ := exists_map_subtype_eq_of_coeff_mem (integerRing E) (fun i => hq1 i)
  have hq₀ : q₀.Monic := by
    rw [Monic, leadingCoeff] at hq ⊢
    rw [natDegree_map_eq_of_injective (integerRing E).subtype_injective, coeff_map] at hq
    exact (integerRing E).subtype_injective (by rw [hq]; rfl)
  rw [← map_divByMonic _ hq₀, ← map_modByMonic _ hq₀]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [coeff_map]; exact ((f₀ /ₘ q₀).coeff i).prop
  · rw [coeff_map]; exact ((f₀ %ₘ q₀).coeff i).prop

theorem hasSmallCoeffsIn_divByMonic_and_modByMonic {δ : ℝ} {f q : M[X]} (hq : q.Monic) (hq1 : HasSmallCoeffsIn E 1 q) (hf : HasSmallCoeffsIn E δ f) :
    HasSmallCoeffsIn E δ (f /ₘ q) ∧ HasSmallCoeffsIn E δ (f %ₘ q) := by
  have hδ := hf.nonneg
  by_cases hf0 : f = 0
  · subst hf0; rw [zero_divByMonic, zero_modByMonic]; exact ⟨hasSmallCoeffsIn_zero hδ, hasSmallCoeffsIn_zero hδ⟩
  obtain ⟨i, hi, hmax⟩ := f.support.exists_max_image (fun i => ‖f.coeff i‖)
    (nonempty_support_iff.2 hf0)
  set a := f.coeff i with ha
  have ha0 : a ≠ 0 := mem_support_iff.1 hi
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hf' : HasSmallCoeffsIn E 1 (C a⁻¹ * f) := fun n => by
    rw [coeff_C_mul]
    refine ⟨E.mul_mem (E.inv_mem (hf i).1) (hf n).1, ?_⟩
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hapos, mul_one]
    by_cases hn : n ∈ f.support
    · exact hmax n hn
    · rw [notMem_support_iff.1 hn, norm_zero]; exact hapos.le
  have hfe : f = C a * (C a⁻¹ * f) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, one_mul]
  obtain ⟨h1, h2⟩ := hasSmallCoeffsIn_one_divByMonic_and_modByMonic hq hq1 hf'
  have huniq := div_modByMonic_unique (f := f) (C a * ((C a⁻¹ * f) /ₘ q))
    (C a * ((C a⁻¹ * f) %ₘ q)) hq ⟨by
      rw [mul_left_comm q, ← mul_add, modByMonic_add_div]
      exact hfe.symm, by
      rw [degree_C_mul ha0]; exact degree_modByMonic_lt _ hq⟩
  rw [huniq.1, huniq.2]
  have key : ∀ P : M[X], HasSmallCoeffsIn E 1 P → HasSmallCoeffsIn E δ (C a * P) := fun P hP n => by
    rw [coeff_C_mul, norm_mul]
    refine ⟨E.mul_mem (hf i).1 (hP n).1, ?_⟩
    calc ‖a‖ * ‖P.coeff n‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left (hP n).2 (norm_nonneg _)
      _ ≤ δ := by rw [mul_one]; exact (hf i).2
  exact ⟨key _ h1, key _ h2⟩

end PowerSpanApproximation
end Desingularization.SemistableReduction.AlgClosedValuedFields
