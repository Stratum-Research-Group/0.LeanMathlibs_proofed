import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Hulls
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GradedLayers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {t : Fin n → K} {s : ℕ}

noncomputable def gradedTerm (t : Fin n → K) (I : basisSet n s → Fin p) : K := ∏ m, t m.1 ^ (I m : ℕ)

open Classical in
noncomputable def gradedCoeff (hgr : gradedBasis v p t s) (x : K) : (basisSet n s → Fin p) → K :=
  if hx : x = 0 then 0 else Classical.choose (hgr.2.2 x hx)

lemma coeff_zero (hgr : gradedBasis v p t s) : gradedCoeff v hgr 0 = 0 := by simp [gradedCoeff]

lemma coeff_lt (hgr : gradedBasis v p t s) (x : K) (hx : x ≠ 0) :
    v (x - ∑ I, gradedTerm t I * gradedCoeff v hgr x I ^ p) < v x := by
  have := Classical.choose_spec (hgr.2.2 x hx)
  simp only [gradedCoeff, hx, dite_false, gradedTerm]
  exact this

lemma coeff_le (hgr : gradedBasis v p t s) (x : K) (I : basisSet n s → Fin p) :
    v (gradedTerm t I * gradedCoeff v hgr x I ^ p) ≤ v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [coeff_zero, (Fact.out : p.Prime).ne_zero]
  have h1 := hgr.1 (gradedCoeff v hgr x) I
  have h2 := coeff_lt v hgr x hx
  have h3 : v (∑ I, gradedTerm t I * gradedCoeff v hgr x I ^ p) = v x := by
    have := Valuation.map_sub_eq_of_lt_left v h2
    rw [sub_sub_cancel] at this
    exact this
  simp only [gradedTerm] at h3 ⊢
  exact h1.trans h3.le

theorem graded_valuation_apply (hgr : gradedBasis v p t s) (B : Subring K) (hB : ∀ m : basisSet n s, t m.1 ∈ B) (N : ℕ) :
    ∀ h : K, h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ i, b i ∈ B) ∧
      (∀ i, v (b i * a i ^ p ^ N) ≤ v h) ∧ v (h - ∑ i, b i * a i ^ p ^ N) < v h := by
  induction N with
  | zero =>
    intro h hh
    refine ⟨1, fun _ => 1, fun _ => h, fun _ => B.one_mem, fun _ => by simp, ?_⟩
    simpa using (Valuation.pos_iff v).2 hh
  | succ N ih =>
    intro h hh
    obtain ⟨r, b, a, hb, hle, hlt⟩ := ih h hh
    have hvh : 0 < v h := (Valuation.pos_iff v).2 hh
    let e := Fintype.equivFin (Fin r × (basisSet n s → Fin p))
    let b' : Fin r × (basisSet n s → Fin p) → K := fun x => b x.1 * gradedTerm t x.2 ^ p ^ N
    let a' : Fin r × (basisSet n s → Fin p) → K := fun x => gradedCoeff v hgr (a x.1) x.2
    refine ⟨Fintype.card (Fin r × (basisSet n s → Fin p)), fun i => b' (e.symm i), fun i => a' (e.symm i),
      ?_, ?_, ?_⟩
    · intro i
      refine B.mul_mem (hb _) (B.pow_mem ?_ _)
      exact B.prod_mem fun m _ => B.pow_mem (hB m) _
    · intro i
      simp only [b', a']
      generalize e.symm i = x
      obtain ⟨i0, I⟩ := x
      have : b i0 * gradedTerm t I ^ p ^ N * gradedCoeff v hgr (a i0) I ^ p ^ (N + 1) =
          b i0 * (gradedTerm t I * gradedCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        rw [mul_pow, ← pow_mul, ← pow_succ']; ring
      rw [this]
      calc v (b i0 * (gradedTerm t I * gradedCoeff v hgr (a i0) I ^ p) ^ p ^ N)
          = v (b i0) * v (gradedTerm t I * gradedCoeff v hgr (a i0) I ^ p) ^ p ^ N := by rw [map_mul, map_pow]
        _ ≤ v (b i0) * v (a i0) ^ p ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (coeff_le v hgr _ _) _) (by positivity)
        _ = v (b i0 * a i0 ^ p ^ N) := by rw [map_mul, map_pow]
        _ ≤ v h := hle i0
    · have hsum : ∑ i, b' (e.symm i) * a' (e.symm i) ^ p ^ (N + 1) =
          ∑ i0, b i0 * (∑ I, gradedTerm t I * gradedCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        rw [Equiv.sum_comp e.symm (fun x => b' x * a' x ^ p ^ (N + 1)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        rw [sum_pow_char_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [b', a']
        rw [mul_pow, ← pow_mul, ← pow_succ']; ring
      rw [hsum]
      have hsplit : h - ∑ i0, b i0 * (∑ I, gradedTerm t I * gradedCoeff v hgr (a i0) I ^ p) ^ p ^ N =
          (h - ∑ i, b i * a i ^ p ^ N) +
            ∑ i0, b i0 * (a i0 - ∑ I, gradedTerm t I * gradedCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        simp only [sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      refine Valuation.map_add_lt v hlt (Valuation.map_sum_lt v hvh.ne' fun i0 _ => ?_)
      rcases eq_or_ne (a i0) 0 with ha | ha
      · rw [ha, coeff_zero]
        simp [(Fact.out : p.Prime).ne_zero, hvh]
      rcases eq_or_ne (b i0) 0 with hb0 | hb0
      · simp [hb0, hvh]
      refine lt_of_lt_of_le ?_ (hle i0)
      rw [map_mul, map_mul, map_pow, map_pow]
      have hb0' : 0 < v (b i0) := (Valuation.pos_iff v).2 hb0
      refine mul_lt_mul_of_pos_left ?_ hb0'
      exact pow_lt_pow_left₀ (coeff_lt v hgr _ ha) (by positivity) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GradedLayers
