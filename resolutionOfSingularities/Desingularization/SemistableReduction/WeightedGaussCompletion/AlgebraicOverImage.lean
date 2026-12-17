import Desingularization.SemistableReduction.WeightedGaussCompletion.PolynomialRootNorms
import Desingularization.SemistableReduction.WeightedGaussCompletion.LowerTriangularMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation

section
variable {N Ω : Type u} [NormedField N] [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

def IsAlgebraicOverImage (f : N →+* Ω) (K : Subfield N) (τ : Ω) : Prop :=
  ∃ P : Polynomial K, P ≠ 0 ∧ P.eval₂ (f.comp K.subtype) τ = 0

omit [IsAlgClosed Ω] in
lemma norm_add_eq_left_of_lt {x y : Ω} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      have := norm_sub_le_max (x + y) y; rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 this with h1 | h1 <;> linarith

omit [IsUltrametricDist Ω] [IsAlgClosed Ω] in
lemma isAlgebraicOverImage_sub_one {f : N →+* Ω} {K : Subfield N} {τ : Ω} (h : IsAlgebraicOverImage f K τ) : IsAlgebraicOverImage f K (τ - 1) := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.comp (Polynomial.X + Polynomial.C 1), Polynomial.comp_X_add_C_ne_zero_iff.2 hP, ?_⟩
  rw [Polynomial.eval₂_comp]
  simp [h0]

lemma exists_norm_gt_norm_add_sub_eq (f : N →+* Ω) (K : Subfield N) (A : Ω) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hfar : ∀ τ, IsAlgebraicOverImage f K τ → s ≤ ‖A - τ‖) :
    ∃ t : Ω, r < ‖t‖ ∧ ∀ τ, IsAlgebraicOverImage f K τ → ‖A + t - τ‖ = ‖A - τ‖ := by
  by_cases hex : ∃ x : Ω, x ≠ 0 ∧ ‖x‖ ≠ 1
  · obtain ⟨x, hx0, hx1⟩ := hex
    obtain ⟨t, h1, h2⟩ := exists_norm_between_of_norm_ne_one x hx0 hx1 hr hrs
    refine ⟨t, h1, fun τ hτ => ?_⟩
    rw [show A + t - τ = (A - τ) + t by ring]
    exact norm_add_eq_left_of_lt (lt_of_lt_of_le h2 (hfar τ hτ))
  · push Not at hex
    have h0 : IsAlgebraicOverImage f K 0 := ⟨Polynomial.X, Polynomial.X_ne_zero, by simp⟩
    have hA1 : ‖A‖ ≤ 1 := by
      by_cases hA : A = 0
      · rw [hA, norm_zero]; exact zero_le_one
      · exact (hex A hA).le
    have hs1 : s ≤ 1 := by
      have := hfar 0 h0; rw [sub_zero] at this; linarith
    refine ⟨1, by rw [norm_one]; linarith, fun τ hτ => ?_⟩
    have hne1 : A - τ ≠ 0 := fun h => by
      have := hfar τ hτ; rw [h, norm_zero] at this; linarith
    have hne2 : A + 1 - τ ≠ 0 := by
      intro h
      have := hfar (τ - 1) (isAlgebraicOverImage_sub_one hτ)
      rw [show A - (τ - 1) = A + 1 - τ by ring, h, norm_zero] at this
      linarith
    rw [hex _ hne1, hex _ hne2]

omit [IsUltrametricDist Ω] [IsAlgClosed Ω] in
lemma ratFuncLiftRingHom_algebraMap {K : Type u} [Field K] (φ : Polynomial K →+* Ω)
    (hφ : nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors Ω).comap φ) (P : Polynomial K) :
    RatFunc.liftRingHom φ hφ (algebraMap _ (RatFunc K) P) = φ P := by
  have := RatFunc.liftRingHom_apply_div φ hφ P 1
  rwa [map_one, div_one, map_one, div_one] at this

lemma exists_isAlgebraicOverImage_norm_sub_lt (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →+* Ω) (hf : ∀ x, ‖f x‖ = ‖x‖) (K : Subfield N) (a : N)
    {r : ℝ} (hr : 0 ≤ r) (hP : ForallIsometricPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ a - ι₂ a‖ ≤ r)) {s : ℝ}
    (hrs : r < s) : ∃ τ : Ω, IsAlgebraicOverImage f K τ ∧ ‖f a - τ‖ < s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hiso⟩ := exists_norm_gt_norm_add_sub_eq f K (f a) hr hrs hcon
  set φ₀ : K →+* Ω := f.comp K.subtype with hφ₀
  set b := f a + t with hb
  have hnorm : ∀ P : Polynomial K, ‖P.eval₂ φ₀ b‖ = ‖P.eval₂ φ₀ (f a)‖ := by
    intro P
    rw [← Polynomial.eval_map, ← Polynomial.eval_map]
    apply norm_eval_eq_of_forall_roots_norm_eq
    intro τ hτ
    have hne := Polynomial.ne_zero_of_mem_roots hτ
    have hroot := (Polynomial.mem_roots hne).1 hτ
    refine hiso τ ⟨P, fun h => hne (by rw [h, Polynomial.map_zero]), ?_⟩
    rw [← Polynomial.eval_map]; exact hroot
  have hnz : ∀ P : Polynomial K, P ≠ 0 → P.eval₂ φ₀ (f a) ≠ 0 := by
    intro P hP0 h
    have := hcon (f a) ⟨P, hP0, h⟩
    rw [sub_self, norm_zero] at this; linarith
  have hnzb : ∀ P : Polynomial K, P ≠ 0 → P.eval₂ φ₀ b ≠ 0 := by
    intro P hP0 h
    have := hnorm P; rw [h, norm_zero] at this
    exact hnz P hP0 (norm_eq_zero.1 this.symm)
  set ψA := Polynomial.eval₂RingHom φ₀ (f a) with hψA
  set ψB := Polynomial.eval₂RingHom φ₀ b with hψB
  have hA : nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors Ω).comap ψA := fun P hP =>
    mem_nonZeroDivisors_of_ne_zero (hnz P (nonZeroDivisors.ne_zero hP))
  have hB : nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors Ω).comap ψB := fun P hP =>
    mem_nonZeroDivisors_of_ne_zero (hnzb P (nonZeroDivisors.ne_zero hP))
  set gA := RatFunc.liftRingHom ψA hA with hgA
  set gB := RatFunc.liftRingHom ψB hB with hgB
  letI : NormedField (RatFunc K) := NormedField.induced (RatFunc K) Ω gA gA.injective
  have hgBn : ∀ x : RatFunc K, ‖gB x‖ = ‖x‖ := by
    intro x
    show ‖gB x‖ = ‖gA x‖
    rw [hgA, hgB, RatFunc.liftRingHom_apply, RatFunc.liftRingHom_apply, norm_div, norm_div]
    simp only [hψA, hψB, Polynomial.coe_eval₂RingHom, hnorm]
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomm⟩ :=
    hAm (RatFunc K) Ω Ω gA gB (fun x => ⟨rfl, hgBn x⟩)
  have hev : ∀ P : Polynomial K, f₁ (ψA P) = f₂ (ψB P) := by
    intro P
    have := congrArg (fun g : RatFunc K →+* S => g (algebraMap _ (RatFunc K) P)) hcomm
    simp only [RingHom.comp_apply, hgA, hgB, ratFuncLiftRingHom_algebraMap] at this
    exact this
  have hK : ∀ x ∈ K, (f₁.comp f) x = (f₂.comp f) x := by
    intro x hx
    have := hev (Polynomial.C ⟨x, hx⟩)
    simp only [hψA, hψB, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, hφ₀,
      RingHom.comp_apply, Subfield.subtype_apply] at this
    simpa using this
  have hX : f₁ (f a) = f₂ b := by
    have := hev Polynomial.X
    simpa [hψA, hψB] using this
  have h := hP S (f₁.comp f) (f₂.comp f) (fun x => ⟨by simp [hf₁, hf], by simp [hf₂, hf]⟩) hK
  simp only [RingHom.comp_apply] at h
  rw [hX, ← map_sub, hf₂, show b - f a = t by rw [hb]; ring] at h
  linarith

end

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation
