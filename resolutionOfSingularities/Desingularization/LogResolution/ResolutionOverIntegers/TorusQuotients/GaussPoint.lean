import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointSupport
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

open Classical in
noncomputable def gaussValue (w : LocalSeminorm k K) (t : ℝ) (ht : 0 < t) (T : K') (hT : Transcendental K T) (x : K') : ℝ :=
  if h : x ∈ gaussPointSupport w t ht T hT then gaussNorm w t (Classical.choose h) / gaussNorm w t (Classical.choose (Classical.choose_spec h))
  else 0

theorem gaussValue_eq_div (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {x : K'} {P Q : (w.R)[X]}
    (hQ : gaussNorm w t Q ≠ 0) (hx : x = evalAt w T P / evalAt w T Q) : gaussValue w t ht T hT x = gaussNorm w t P / gaussNorm w t Q := by
  have hm : x ∈ gaussPointSupport w t ht T hT := ⟨P, Q, hQ, hx⟩
  unfold gaussValue
  rw [dif_pos hm]
  obtain ⟨h1, h2⟩ := Classical.choose_spec (Classical.choose_spec hm)
  exact gaussNorm_div_eq_of_evalAt_div_eq w ht hT h1 hQ (h2.symm.trans hx)

theorem gaussNorm_pos_of_ne_zero (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {Q : (w.R)[X]} (hQ : gaussNorm w t Q ≠ 0) : 0 < gaussNorm w t Q :=
  lt_of_le_of_ne (gaussNorm_nonneg w ht.le _) (Ne.symm hQ)

noncomputable def gaussPoint (w : LocalSeminorm k K) (t : ℝ) (ht : 0 < t) (T : K') (hT : Transcendental K T) : LocalSeminorm k K' where
  R := gaussPointSupport w t ht T hT
  v := gaussValue w t ht T hT
  junk x hx := by unfold gaussValue; rw [dif_neg hx]
  nonneg x := by
    unfold gaussValue; split_ifs
    · exact div_nonneg (gaussNorm_nonneg w ht.le _) (gaussNorm_nonneg w ht.le _)
    · exact le_rfl
  one := by
    rw [gaussValue_eq_div w ht hT (P := 1) (Q := 1) (by rw [gaussNorm_one]; exact one_ne_zero) (by rw [evalAt_one, div_one]), gaussNorm_one,
      div_one]
  mul x hx y hy := by
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    rw [gaussValue_eq_div w ht hT h₁ rfl, gaussValue_eq_div w ht hT h₂ rfl, gaussValue_eq_div w ht hT (P := P₁ * P₂) (Q := Q₁ * Q₂)
      (by rw [gaussNorm_mul w ht]; exact mul_ne_zero h₁ h₂) (by rw [evalAt_mul, evalAt_mul, div_mul_div_comm]), gaussNorm_mul w ht,
      gaussNorm_mul w ht, div_mul_div_comm]
  add x hx y hy := by
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    rw [gaussValue_eq_div w ht hT h₁ rfl, gaussValue_eq_div w ht hT h₂ rfl, gaussValue_eq_div w ht hT (P := P₁ * Q₂ + Q₁ * P₂) (Q := Q₁ * Q₂)
      (by rw [gaussNorm_mul w ht]; exact mul_ne_zero h₁ h₂)
      (by rw [evalAt_add, evalAt_mul, evalAt_mul, evalAt_mul, div_add_div _ _ (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT h₁) (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT h₂)])]
    have hq1 := gaussNorm_pos_of_ne_zero w ht h₁
    have hq2 := gaussNorm_pos_of_ne_zero w ht h₂
    rw [gaussNorm_mul w ht, div_le_iff₀ (mul_pos hq1 hq2)]
    calc gaussNorm w t (P₁ * Q₂ + Q₁ * P₂) ≤ max (gaussNorm w t (P₁ * Q₂)) (gaussNorm w t (Q₁ * P₂)) := gaussNorm_add_le w ht.le _ _
      _ = max (gaussNorm w t P₁ / gaussNorm w t Q₁) (gaussNorm w t P₂ / gaussNorm w t Q₂) * (gaussNorm w t Q₁ * gaussNorm w t Q₂) := by
        rw [gaussNorm_mul w ht, gaussNorm_mul w ht, max_mul_of_nonneg _ _ (mul_pos hq1 hq2).le]
        congr 1 <;> field_simp
  triv c := by
    rw [gaussValue_eq_div w ht hT (P := C (algebraMap k w.R c)) (Q := 1) (by rw [gaussNorm_one]; exact one_ne_zero)
      (by rw [evalAt_C, evalAt_one, div_one]; simp [IsScalarTower.algebraMap_apply k K K']), gaussNorm_one, div_one, gaussNorm_C]
    simpa using w.triv c
  supp x hx := by
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    rw [gaussValue_eq_div w ht hT hQ rfl, div_eq_zero_iff, or_iff_left hQ]
    constructor
    · rintro hP ⟨-, hne, P', Q', hQ', e⟩
      have h1 : evalAt w T (P * P') / evalAt w T (Q * Q') = evalAt w T 1 / evalAt w T 1 := by
        rw [evalAt_mul, evalAt_mul, ← div_mul_div_comm, ← e, mul_inv_cancel₀ hne, evalAt_one, div_one]
      have := gaussNorm_div_eq_of_evalAt_div_eq w ht hT (by rw [gaussNorm_mul w ht]; exact mul_ne_zero hQ hQ') (by rw [gaussNorm_one]; exact one_ne_zero) h1
      rw [gaussNorm_mul w ht, hP, zero_mul, zero_div, gaussNorm_one, div_one] at this
      exact zero_ne_one this
    · intro hn
      by_contra hP
      exact hn ⟨⟨P, Q, hQ, rfl⟩, div_ne_zero (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT hP) (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT hQ), Q, P, hP, by rw [inv_div]⟩

theorem gaussPoint_point (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) :
    (gaussPoint w t ht T hT).R = gaussPointSupport w t ht T hT := rfl

theorem gaussPoint_apply (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) (x : K') :
    (gaussPoint w t ht T hT).v x = gaussValue w t ht T hT x := rfl

theorem evalAt_mem_gaussPointSupport (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) (P : (w.R)[X]) :
    evalAt w T P ∈ gaussPointSupport w t ht T hT :=
  ⟨P, 1, by rw [gaussNorm_one]; exact one_ne_zero, by rw [evalAt_one, div_one]⟩

theorem gaussValue_evalAt (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) (P : (w.R)[X]) :
    gaussValue w t ht T hT (evalAt w T P) = gaussNorm w t P := by
  rw [gaussValue_eq_div w ht hT (P := P) (Q := 1) (by rw [gaussNorm_one]; exact one_ne_zero) (by rw [evalAt_one, div_one]), gaussNorm_one, div_one]

theorem gaussValue_algebraMap_coe (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) (a : w.R) :
    algebraMap K K' (a : K) ∈ gaussPointSupport w t ht T hT ∧ gaussValue w t ht T hT (algebraMap K K' (a : K)) = w.v (a : K) := by
  rw [← evalAt_C]
  exact ⟨evalAt_mem_gaussPointSupport w ht hT _, by rw [gaussValue_evalAt, gaussNorm_C]⟩

theorem gaussValue_generator (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) :
    T ∈ gaussPointSupport w t ht T hT ∧ gaussValue w t ht T hT T = t := by
  have h1 : gaussNorm w t (1 : (w.R)[X]) ≠ 0 := by rw [gaussNorm_one]; exact one_ne_zero
  have e : T = evalAt w T X / evalAt w T 1 := by rw [evalAt_X, evalAt_one, div_one]
  exact ⟨⟨X, 1, h1, e⟩, by rw [gaussValue_eq_div w ht hT h1 e, gaussNorm_one, div_one, gaussNorm_X]⟩

theorem gaussValue_generator_inv (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) :
    T⁻¹ ∈ gaussPointSupport w t ht T hT ∧ gaussValue w t ht T hT T⁻¹ = t⁻¹ := by
  have hX : gaussNorm w t X ≠ 0 := by rw [gaussNorm_X]; exact ht.ne'
  have e : T⁻¹ = evalAt w T 1 / evalAt w T X := by rw [evalAt_one, evalAt_X, one_div]
  exact ⟨⟨1, X, hX, e⟩, by rw [gaussValue_eq_div w ht hT hX e, gaussNorm_one, gaussNorm_X, one_div]⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
