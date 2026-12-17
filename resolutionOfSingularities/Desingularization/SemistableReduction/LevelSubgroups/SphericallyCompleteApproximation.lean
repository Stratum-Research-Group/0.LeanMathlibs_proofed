import Desingularization.SemistableReduction.LevelSubgroups.BaseFieldEmbeddingResidue
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AnalyticFrames

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

lemma exists_best_approximation_of_sphericallyComplete (hK : Desingularization.AbsorbingWords.SphericallyComplete K') {r : ℕ} (m : Fin r → M) (w : M) :
    ∃ c : Fin r → M, (∀ l, c l ∈ K') ∧ ∀ c' : Fin r → M, (∀ l, c' l ∈ K') →
      ‖w - ∑ l, c l * m l‖ ≤ ‖w - ∑ l, c' l * m l‖ := by
  obtain ⟨c, hc⟩ := Desingularization.SemistableReduction.AlgClosedValuedFields.BestApproximation.exists_forall_norm_sub_sum_smul_le (N := 1) K' hK r (fun l _ => m l) (fun _ => w)
  have key : ∀ c : Fin r → K', ((fun _ : Fin 1 => w) - ∑ i, (c i : M) • fun _ : Fin 1 => m i) =
      fun _ => w - ∑ l, (c l : M) * m l := by
    intro c
    funext x
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨fun l => c l, fun l => (c l).2, fun c' hc' => ?_⟩
  have h := hc (fun l => ⟨c' l, hc' l⟩)
  rw [key, key, pi_norm_const, pi_norm_const] at h
  exact h

variable (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hv : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
  (A : Subring M) (hA : K'.toSubring ≤ A)
include hK hv hA

lemma exists_orthonormal_family_of_mem : ∀ (t : ℕ) (w : Fin t → M), (∀ i, w i ∈ A) → ∃ (r : ℕ) (m : Fin r → M) (a : Fin t → Fin r → M),
      (∀ l, m l ∈ A ∧ ‖m l‖ = 1) ∧ (∀ i l, a i l ∈ K') ∧
      (∀ c : Fin r → M, (∀ l, c l ∈ K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * m l‖) ∧
      ∀ i, w i = ∑ l, a i l * m l := by
  intro t
  induction t with
  | zero =>
    intro w _
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun l => Fin.elim0 l, fun i => Fin.elim0 i,
      fun _ _ l => Fin.elim0 l, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro w hw
    obtain ⟨r, m, a, hm, ha, horth, hwa⟩ := ih (fun i => w (Fin.castSucc i)) (fun i => hw _)
    obtain ⟨c, hcK, hc⟩ := exists_best_approximation_of_sphericallyComplete K' hK m (w (Fin.last t))
    set d := w (Fin.last t) - ∑ l, c l * m l with hd
    have hcA : ∀ l, c l ∈ A := fun l => hA (hcK l)
    have hdA : d ∈ A := A.sub_mem (hw _) (A.sum_mem fun l _ => A.mul_mem (hcA l) (hm l).1)
    by_cases hd0 : d = 0
    · refine ⟨r, m, Fin.lastCases c a, hm, ?_, horth, ?_⟩
      · intro i l
        induction i using Fin.lastCases with
        | last => simpa using hcK l
        | cast i => simpa using ha i l
      · intro i
        induction i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; rw [← sub_eq_zero, ← hd, hd0]
        | cast i => simpa using hwa i
    · obtain ⟨lam, hlK, hln⟩ := hv ‖d‖⁻¹ (by positivity)
      have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
      have hl0 : lam ≠ 0 := by
        intro h
        rw [h, norm_zero] at hln
        exact (inv_ne_zero hdn) hln.symm
      have hld : ‖lam * d‖ = 1 := by rw [norm_mul, hln, inv_mul_cancel₀ hdn]
      refine ⟨r + 1, Fin.snoc m (lam * d),
        Fin.lastCases (Fin.snoc c lam⁻¹) (fun i => Fin.snoc (a i) 0), ?_, ?_, ?_, ?_⟩
      · intro l
        induction l using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact ⟨A.mul_mem (hA hlK) hdA, hld⟩
        | cast l => simpa using hm l
      · intro i l
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          induction l using Fin.lastCases with
          | last => simpa using K'.inv_mem hlK
          | cast l => simpa using hcK l
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          induction l using Fin.lastCases with
          | last => simpa using K'.zero_mem
          | cast l => simpa using ha i l
      · intro c' hc' l'
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        set S := ∑ l : Fin r, c' (Fin.castSucc l) * m l with hS
        set e := c' (Fin.last r) with he
        have h1 : ‖e‖ ≤ ‖S + e * (lam * d)‖ := by
          by_cases he0 : e = 0
          · rw [he0, norm_zero]; exact norm_nonneg _
          have hel : e * lam ≠ 0 := mul_ne_zero he0 hl0
          have hrw : S + e * (lam * d) =
              (e * lam) * (w (Fin.last t) - ∑ l, (c l - c' (Fin.castSucc l) / (e * lam)) * m l) := by
            rw [hd, hS]
            simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
            have hx : ∀ l, e * lam * (c' (Fin.castSucc l) / (e * lam) * m l) =
                c' (Fin.castSucc l) * m l := by
              intro l
              field_simp
            simp only [hx]
            ring
          have hmem : ∀ l, c l - c' (Fin.castSucc l) / (e * lam) ∈ K' := fun l =>
            K'.sub_mem (hcK l) (K'.div_mem (hc' _) (K'.mul_mem (hc' _) hlK))
          rw [hrw, norm_mul, norm_mul]
          calc ‖e‖ = ‖e‖ * ‖lam‖ * ‖d‖ := by rw [mul_assoc, hln, inv_mul_cancel₀ hdn, mul_one]
            _ ≤ _ := mul_le_mul_of_nonneg_left (hc _ hmem) (by positivity)
        have h2 : ‖S‖ ≤ ‖S + e * (lam * d)‖ := by
          have hx : S = (S + e * (lam * d)) + (-(e * (lam * d))) := by ring
          calc ‖S‖ = ‖(S + e * (lam * d)) + (-(e * (lam * d)))‖ := by rw [← hx]
            _ ≤ max ‖S + e * (lam * d)‖ ‖-(e * (lam * d))‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ _ := by
              rw [norm_neg, norm_mul, hld, mul_one]
              exact max_le le_rfl h1
        induction l' using Fin.lastCases with
        | last => exact h1
        | cast l => exact (horth (fun l => c' (Fin.castSucc l)) (fun l => hc' _) l).trans h2
      · intro i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul, hd]
          ring
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
          exact hwa i

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
