import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.PBasisCoefficients
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {t : Fin n → K} {s : ℕ}

noncomputable def basisMonomial (t : Fin n → K) (I : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) : K := ∏ m, t m.1 ^ (I m : ℕ)

open Classical in
noncomputable def pBasisCoeff (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (x : K) : (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K :=
  if hx : x = 0 then 0 else Classical.choose (hgr.2.2 x hx)

lemma pBasisCoeff_zero (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) : pBasisCoeff v hgr 0 = 0 := by simp [pBasisCoeff]

lemma valuation_sub_sum_basisMonomial_mul_pBasisCoeff_lt (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (x : K) (hx : x ≠ 0) :
    v (x - ∑ I, basisMonomial t I * pBasisCoeff v hgr x I ^ p) < v x := by
  have := Classical.choose_spec (hgr.2.2 x hx)
  simp only [pBasisCoeff, hx, dite_false, basisMonomial]
  exact this

lemma valuation_basisMonomial_mul_pBasisCoeff_pow_le (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (x : K) (I : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) :
    v (basisMonomial t I * pBasisCoeff v hgr x I ^ p) ≤ v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [pBasisCoeff_zero, (Fact.out : p.Prime).ne_zero]
  have h1 := hgr.1 (pBasisCoeff v hgr x) I
  have h2 := valuation_sub_sum_basisMonomial_mul_pBasisCoeff_lt v hgr x hx
  have h3 : v (∑ I, basisMonomial t I * pBasisCoeff v hgr x I ^ p) = v x := by
    have := Valuation.map_sub_eq_of_lt_left v h2
    rw [sub_sub_cancel] at this
    exact this
  simp only [basisMonomial] at h3 ⊢
  exact h1.trans h3.le

theorem exists_sum_mul_pow_pow_valuation_sub_lt (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (B : Subring K) (hB : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ B) (N : ℕ) :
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
    let e := Fintype.equivFin (Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p))
    let b' : Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K := fun x => b x.1 * basisMonomial t x.2 ^ p ^ N
    let a' : Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K := fun x => pBasisCoeff v hgr (a x.1) x.2
    refine ⟨Fintype.card (Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p)), fun i => b' (e.symm i), fun i => a' (e.symm i),
      ?_, ?_, ?_⟩
    · intro i
      refine B.mul_mem (hb _) (B.pow_mem ?_ _)
      exact B.prod_mem fun m _ => B.pow_mem (hB m) _
    · intro i
      simp only [b', a']
      generalize e.symm i = x
      obtain ⟨i0, I⟩ := x
      have : b i0 * basisMonomial t I ^ p ^ N * pBasisCoeff v hgr (a i0) I ^ p ^ (N + 1) =
          b i0 * (basisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        rw [mul_pow, ← pow_mul, ← pow_succ']; ring
      rw [this]
      calc v (b i0 * (basisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N)
          = v (b i0) * v (basisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by rw [map_mul, map_pow]
        _ ≤ v (b i0) * v (a i0) ^ p ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (valuation_basisMonomial_mul_pBasisCoeff_pow_le v hgr _ _) _) (by positivity)
        _ = v (b i0 * a i0 ^ p ^ N) := by rw [map_mul, map_pow]
        _ ≤ v h := hle i0
    · have hsum : ∑ i, b' (e.symm i) * a' (e.symm i) ^ p ^ (N + 1) =
          ∑ i0, b i0 * (∑ I, basisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        rw [Equiv.sum_comp e.symm (fun x => b' x * a' x ^ p ^ (N + 1)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        rw [sum_pow_char_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [b', a']
        rw [mul_pow, ← pow_mul, ← pow_succ']; ring
      rw [hsum]
      have hsplit : h - ∑ i0, b i0 * (∑ I, basisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N =
          (h - ∑ i, b i * a i ^ p ^ N) +
            ∑ i0, b i0 * (a i0 - ∑ I, basisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        simp only [sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      refine Valuation.map_add_lt v hlt (Valuation.map_sum_lt v hvh.ne' fun i0 _ => ?_)
      rcases eq_or_ne (a i0) 0 with ha | ha
      · rw [ha, pBasisCoeff_zero]
        simp [(Fact.out : p.Prime).ne_zero, hvh]
      rcases eq_or_ne (b i0) 0 with hb0 | hb0
      · simp [hb0, hvh]
      refine lt_of_lt_of_le ?_ (hle i0)
      rw [map_mul, map_mul, map_pow, map_pow]
      have hb0' : 0 < v (b i0) := (Valuation.pos_iff v).2 hb0
      refine mul_lt_mul_of_pos_left ?_ hb0'
      exact pow_lt_pow_left₀ (valuation_sub_sum_basisMonomial_mul_pBasisCoeff_lt v hgr _ ha) (by positivity) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end
end Desingularization.SemistableReduction.AffinoidFrames.PBasisCoefficients
