import Desingularization.LogResolution.AdditivePolynomials.CombinationSupNorm
open Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {ι : Type*} [Nonempty ι] {r : ℕ}
  {A : Fin r → ι → E} {B : ℝ} (hB : ∀ s I, ‖A s I‖ ≤ B)
include hB

theorem combinationSupNorm_map_le (F : Subfield E) (hF : IsComplete (F : Set E)) (e : E ≃+* E)
    (hiso : ∀ x, ‖e x‖ = ‖x‖) (heF : ∀ x ∈ F, e x ∈ F) (hAF : ∀ s I, A s I ∈ F)
    (hinv : ∀ x : Fin r → E, (∀ s, x s ∈ F) → combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x) (c : Fin r → E) :
    combinationSupNorm A (fun s => e (c s)) ≤ combinationSupNorm A c := by
  have key : ∀ θ : ℝ, 0 < θ → θ < 1 → θ * combinationSupNorm A (fun s => e (c s)) ≤ combinationSupNorm A c := by
    intro θ h0 h1
    obtain ⟨m, π, x, hxF, hc, ho⟩ := exists_isOrthogonal_decomposition F hF r c θ h0 h1
    set y : Fin m → ι → E := fun k I => ∑ s, x k s * A s I with hy
    have hyF : ∀ k I, y k I ∈ F := fun k I =>
      F.sum_mem fun s _ => F.mul_mem (hxF k s) (hAF s I)
    have hsplit : ∀ I, ∑ s, c s * A s I = ∑ k, π k * y k I := by
      intro I
      simp only [hc, hy, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
    have hsplit' : ∀ I, ∑ s, e (c s) * A s I = ∑ k, e (π k) * ∑ s, e (x k s) * A s I := by
      intro I
      simp only [hc, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
    have hN0 := combinationSupNorm_nonneg (A := A) c
    have h1k : ∀ k, ‖π k‖ * combinationSupNorm A (x k) ≤ combinationSupNorm A c / θ := by
      intro k
      rw [le_div_iff₀ h0]
      by_cases hk : π k = 0
      · rw [hk, norm_zero, zero_mul, zero_mul]; exact hN0
      · have hpk : 0 < θ * ‖π k‖ := mul_pos h0 (norm_pos_iff.2 hk)
        have : combinationSupNorm A (x k) ≤ combinationSupNorm A c / (θ * ‖π k‖) := by
          refine combinationSupNorm_le hB fun I => ?_
          rw [le_div_iff₀ hpk]
          have := ho (fun k => y k I) (fun k => hyF k I) k
          rw [← hsplit] at this
          calc ‖∑ s, x k s * A s I‖ * (θ * ‖π k‖) = θ * (‖π k‖ * ‖y k I‖) := by rw [hy]; ring
            _ ≤ _ := this.trans (norm_sum_mul_le_combinationSupNorm hB c I)
        rw [le_div_iff₀ hpk] at this
        nlinarith
    have h2 : combinationSupNorm A (fun s => e (c s)) ≤ combinationSupNorm A c / θ := by
      refine combinationSupNorm_le hB fun I => ?_
      rw [hsplit']
      refine norm_sum_le_of_ultrametric _ _ (div_nonneg hN0 h0.le) fun k _ => ?_
      rw [norm_mul, hiso]
      refine le_trans ?_ (h1k k)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← hinv (x k) (hxF k)]
      exact norm_sum_mul_le_combinationSupNorm hB (fun s => e (x k s)) I
    rw [le_div_iff₀ h0] at h2
    linarith
  by_contra hlt
  push Not at hlt
  have hN0 := combinationSupNorm_nonneg (A := A) c
  set a := combinationSupNorm A c
  set b := combinationSupNorm A (fun s => e (c s))
  have hb : 0 < b := lt_of_le_of_lt hN0 hlt
  have := key ((a / b + 1) / 2) (by positivity) (by
    have : a / b < 1 := (div_lt_one hb).2 hlt
    linarith)
  have e1 : (a / b + 1) / 2 * b = (a + b) / 2 := by field_simp
  linarith

theorem combinationSupNorm_map_of_mem_closure (hB0 : 0 ≤ B) (e : E ≃+* E) (hiso : ∀ x, ‖e x‖ = ‖x‖) (R : Subring E)
    (hinv : ∀ x : Fin r → E, (∀ s, x s ∈ R) → combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x) (x : Fin r → E)
    (hx : ∀ s, x s ∈ (Subfield.closure (R : Set E)).topologicalClosure) :
    combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x := by
  classical
  have hfrac : ∀ x : Fin r → E, (∀ s, x s ∈ Subfield.closure (R : Set E)) →
      combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x := by
    intro x hx
    have hab : ∀ s, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x s = a / b := by
      intro s
      obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hx s)
      rw [Subring.closure_eq] at ha hb
      by_cases hb0 : b = 0
      · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [← hab, hb0]; simp⟩
      · exact ⟨a, ha, b, hb, hb0, hab.symm⟩
    choose a ha b hb hb0 hxab using hab
    set P := ∏ s, b s with hP
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => hb0 s
    have hPR : ∀ s, P * x s ∈ R := by
      intro s
      have e1 : P * x s = a s * ∏ t ∈ Finset.univ.erase s, b t := by
        rw [hxab s, hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
        field_simp [hb0 s]
      rw [e1]
      exact R.mul_mem (ha s) (R.prod_mem fun t _ => hb t)
    have h1 := hinv (fun s => P * x s) hPR
    simp only [map_mul] at h1
    rw [combinationSupNorm_mul_left hB (e P) (fun s => e (x s)), combinationSupNorm_mul_left hB P x, hiso] at h1
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 hP0) h1
  have hle : ∀ x : Fin r → E, (∀ s, x s ∈ (Subfield.closure (R : Set E)).topologicalClosure) →
      ∀ ε : ℝ, 0 < ε → combinationSupNorm A (fun s => e (x s)) ≤ max (combinationSupNorm A x) (ε * B) ∧
        combinationSupNorm A x ≤ max (combinationSupNorm A (fun s => e (x s))) (ε * B) := by
    intro x hx ε hε
    have hy : ∀ s, ∃ y ∈ Subfield.closure (R : Set E), ‖x s - y‖ ≤ ε := by
      intro s
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (hx s) ε hε
      exact ⟨y, hy, by rw [← dist_eq_norm]; exact hd.le⟩
    choose y hyF hyd using hy
    have hey : ∀ s, ‖e (x s) - e (y s)‖ ≤ ε := fun s => by rw [← map_sub, hiso]; exact hyd s
    have h1 := combinationSupNorm_le_max hB hB0 hε.le hyd
    have h2 := combinationSupNorm_le_max hB hB0 hε.le hey
    have hyd' : ∀ s, ‖y s - x s‖ ≤ ε := fun s => by rw [norm_sub_rev]; exact hyd s
    have hey' : ∀ s, ‖e (y s) - e (x s)‖ ≤ ε := fun s => by rw [norm_sub_rev]; exact hey s
    have h3 := combinationSupNorm_le_max hB hB0 hε.le hyd'
    have h4 := combinationSupNorm_le_max hB hB0 hε.le hey'
    rw [hfrac y hyF] at h2 h4
    constructor
    · exact h2.trans (max_le (h3.trans (le_refl _)) (le_max_right _ _))
    · exact h1.trans (max_le h4 (le_max_right _ _))
  have hle' : ∀ a b : ℝ, 0 ≤ a → (∀ ε : ℝ, 0 < ε → b ≤ max a (ε * B)) → b ≤ a := by
    intro a b ha h
    by_contra hlt
    push Not at hlt
    have hpos : 0 < b - a := by linarith
    have := h ((b - a) / (2 * (B + 1))) (by positivity)
    have h5 : (b - a) / (2 * (B + 1)) * B < b := by
      have : (b - a) / (2 * (B + 1)) * B ≤ (b - a) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    rcases le_max_iff.1 this with h6 | h6 <;> linarith
  exact le_antisymm (hle' _ _ (combinationSupNorm_nonneg x) fun ε hε => (hle x hx ε hε).1)
    (hle' _ _ (combinationSupNorm_nonneg _) fun ε hε => (hle x hx ε hε).2)

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
