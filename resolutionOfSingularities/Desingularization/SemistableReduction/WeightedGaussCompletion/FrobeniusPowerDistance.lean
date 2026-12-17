import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisProperties
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {p : ℕ} [Fact p.Prime] [CharP N p]
  {K : Subfield N} {n : ℕ} {z : Fin n → K}

lemma neg_pow_char (y : N) : (-y) ^ p = -(y ^ p) := by
  have := sub_pow_char (p := p) (0 : N) y
  rw [zero_sub, zero_pow (Fact.out : p.Prime).ne_zero, zero_sub] at this
  exact this

lemma exists_norm_sub_pow_le_norm_pow_char_sub (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) (κ : K) :
    ∃ κ₁ : K, ∀ x : N, ‖x - κ₁‖ ^ p ≤ ‖x ^ p - κ‖ := by
  obtain ⟨c, hc⟩ := hz.1 κ
  set I₀ : Fin n → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩ with hI₀
  refine ⟨c I₀, fun x => ?_⟩
  set d : (Fin n → Fin p) → N := fun I => if I = I₀ then x - (c I₀ : N) else -(c I : N) with hdd
  have key := (hz'.2 d I₀).1
  have hdI₀ : d I₀ = x - (c I₀ : N) := by simp [hdd]
  have hd : ∀ I, d I ^ p = (if I = I₀ then x ^ p else 0) - (c I : N) ^ p := by
    intro I
    by_cases h : I = I₀
    · rw [h, hdI₀, sub_pow_char, if_pos rfl]
    · simp only [hdd, if_neg h, zero_sub]; exact neg_pow_char _
  have hκ : (κ : N) = ∑ I, (∏ m, ((z m : K) : N) ^ (I m : ℕ)) * (c I : N) ^ p := by
    rw [hc]; push_cast; rfl
  have e : ∑ I, (∏ m, (z m : N) ^ (I m : ℕ)) * d I ^ p = x ^ p - κ := by
    simp_rw [hd, mul_sub, Finset.sum_sub_distrib]
    rw [hκ]
    congr 1
    rw [Finset.sum_eq_single I₀ (fun I _ h => by rw [if_neg h, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    simp [hI₀]
  rw [e, hdI₀] at key
  exact key

lemma exists_norm_sub_pow_le_norm_pow_char_pow_sub (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) :
    ∀ (e : ℕ) (κ : K), ∃ κ₀ : K, ∀ x : N, ‖x - κ₀‖ ^ (p ^ e) ≤ ‖x ^ (p ^ e) - κ‖
  | 0, κ => ⟨κ, fun x => by simp⟩
  | e + 1, κ => by
    obtain ⟨κ₁, h₁⟩ := exists_norm_sub_pow_le_norm_pow_char_sub hz hz' κ
    obtain ⟨κ₀, h₀⟩ := exists_norm_sub_pow_le_norm_pow_char_pow_sub hz hz' e κ₁
    refine ⟨κ₀, fun x => ?_⟩
    rw [pow_succ, pow_mul, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (h₀ x) p).trans (h₁ _)

end

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation
