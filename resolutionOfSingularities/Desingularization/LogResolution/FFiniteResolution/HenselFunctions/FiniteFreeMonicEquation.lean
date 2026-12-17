import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CharpolyRingHom
open Polynomial TensorProduct AdicCompletion

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.FiniteAlgebraCompletion

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_le_one_of_monic_of_isRoot (p : F[X]) (hp : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1) (x : F)
    (hx : p.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set n := p.natDegree
  have hx1 : (1 : ℝ) ≤ ‖x‖ := hlt.le
  have hsplit := hp.as_sum
  rw [hsplit, eval_add, eval_pow, eval_X, eval_finsetSum] at hx
  have hS : ‖∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x‖ < ‖x‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [h0]
    have hb : ‖∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x‖ / ‖x‖ ^ (n - 1) ≤ 1 := by
      have hxn : (0 : ℝ) < ‖x‖ ^ (n - 1) := pow_pos (lt_of_lt_of_le one_pos hx1) _
      have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hlt; linarith
      have := norm_sum_le_one (Finset.range n)
        (fun i => (C (p.coeff i) * X ^ i).eval x / x ^ (n - 1)) (fun i hi => by
          simp only [eval_mul, eval_C, eval_pow, eval_X, norm_div, norm_mul, norm_pow]
          rw [div_le_one hxn]
          have hi' : i ≤ n - 1 := by simp at hi; omega
          calc ‖p.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
                mul_le_mul (hc i) (pow_le_pow_right₀ hx1 hi') (by positivity) zero_le_one
            _ = ‖x‖ ^ (n - 1) := one_mul _)
      rwa [← Finset.sum_div, norm_div, norm_pow] at this
    have hxn : (0 : ℝ) < ‖x‖ ^ (n - 1) := pow_pos (lt_of_lt_of_le one_pos hx1) _
    rw [div_le_one hxn] at hb
    calc _ ≤ ‖x‖ ^ (n - 1) := hb
      _ < ‖x‖ ^ (n - 1) * ‖x‖ := lt_mul_of_one_lt_right hxn hlt
      _ = ‖x‖ ^ n := by rw [← pow_succ]; congr 1; omega
  have : x ^ n = -∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x :=
    eq_neg_of_add_eq_zero_left hx
  have h2 : ‖x‖ ^ n = ‖∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x‖ := by
    rw [← norm_pow, this, norm_neg]
  linarith

lemma isAdmissible_map_of_finite {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] [Module.Finite A E]
    (I : Ideal A) (π : A →+* F) (hπ : IsAdmissible I π) (χ : E →+* F) (hχ : χ.comp (algebraMap A E) = π) :
    IsAdmissible (I.map (algebraMap A E)) χ := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · obtain ⟨p, hp, hpe⟩ := (Algebra.IsIntegral.isIntegral (R := A) e)
    refine norm_le_one_of_monic_of_isRoot (p.map π) (hp.map π)
      (fun i => by rw [coeff_map]; exact hπ.1 _) _ ?_
    rw [eval_map, ← hχ, ← hom_eval₂, hpe, _root_.map_zero]
  · induction he using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← RingHom.comp_apply, hχ]; exact hπ.2 a ha
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      calc ‖χ c‖ * ‖χ x‖ ≤ 1 * ‖χ x‖ := mul_le_mul_of_nonneg_right (by
            obtain ⟨p, hp, hpe⟩ := (Algebra.IsIntegral.isIntegral (R := A) c)
            refine norm_le_one_of_monic_of_isRoot (p.map π) (hp.map π)
              (fun i => by rw [coeff_map]; exact hπ.1 _) _ ?_
            rw [eval_map, ← hχ, ← hom_eval₂, hpe, _root_.map_zero]) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hx
end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.FiniteAlgebraCompletion
