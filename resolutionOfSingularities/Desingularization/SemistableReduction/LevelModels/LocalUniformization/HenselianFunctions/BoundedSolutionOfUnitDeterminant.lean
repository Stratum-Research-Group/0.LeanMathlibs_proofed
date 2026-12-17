import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SmallLinearSystemEstimates
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.BoundedSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem exists_norm_le_solution_of_det_norm_eq_one {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] {e D p : ℕ} (hp : 2 ≤ p)
    (α : Fin e → Fin e → ℕ → Ω) (β : Fin e → Ω) (R : ℝ) (hR : 1 ≤ R) (hα : ∀ l j i, ‖α l j i‖ ≤ 1)
    (hA : ‖(Matrix.of fun l j => α l j D).det‖ = 1) (hβ : ∀ l, ‖β l‖ ≤ R ^ p ^ D) :
    ∃ s : Fin e → Ω, (∀ l, ∑ j, ∑ i ∈ Finset.range (D + 1), α l j i * s j ^ p ^ i + β l = 0) ∧
      ∀ j, ‖s j‖ ≤ R := by
  classical
  set A : Matrix (Fin e) (Fin e) Ω := Matrix.of fun l j => α l j D with hAdef
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 fun h => by
    rw [h, norm_zero] at hA; exact zero_ne_one hA
  set B := A⁻¹ with hBdef
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hdet
  have hB : ∀ i j, ‖B i j‖ ≤ 1 := norm_inv_apply_le_one A (fun i j => hα i j D) hA
  set q := p ^ D with hqdef
  have hq : 0 < q := pow_pos (by omega) D
  have hlt : ∀ i < D, p ^ i ≤ q - 1 := fun i hi => by
    have := Nat.pow_lt_pow_right (show 1 < p by omega) hi; omega
  let α' : Fin e → Fin e → ℕ → Ω := fun m j i => ∑ l, B m l * α l j i
  let β' : Fin e → Ω := fun m => ∑ l, B m l * β l
  let P : Fin e → MvPolynomial (Fin e) Ω := fun m =>
    ∑ j, ∑ i ∈ Finset.range D, C (α' m j i) * X j ^ p ^ i + C (β' m)
  have hPe : ∀ x m, eval x (P m) = ∑ j, ∑ i ∈ Finset.range D, α' m j i * x j ^ p ^ i + β' m := by
    intro x m; simp [P]
  have hPd : ∀ m, (P m).totalDegree < q := by
    intro m
    refine lt_of_le_of_lt ?_ (Nat.sub_lt hq one_pos)
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le _))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow, zero_add]
    exact hlt i (Finset.mem_range.1 hi)
  obtain ⟨x, hx⟩ := exists_pow_add_eval_eq_zero hq P hPd
  have hkey := mulVec_sum_pow_pow_eq (p := p) α β B hBA x
  set v : Fin e → Ω := fun l => ∑ j, ∑ i ∈ Finset.range (D + 1), α l j i * x j ^ p ^ i + β l with hv
  have hBv : B.mulVec v = 0 := by
    funext m
    rw [hkey m]
    have := hx m
    rw [hPe] at this
    simpa using this
  have hv0 : v = 0 := by
    have : (A * B).mulVec v = A.mulVec (B.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [hAB, Matrix.one_mulVec, hBv, Matrix.mulVec_zero] at this
    exact this
  refine ⟨x, fun l => congrFun hv0 l, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨j₀, hj₀⟩ := hc
  have : Nonempty (Fin e) := ⟨j₀⟩
  obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖x i‖)
  set M := ‖x m‖ with hMdef
  have hM1 : R < M := hj₀.trans_le (hm j₀)
  have hM1' : 1 < M := lt_of_le_of_lt hR hM1
  set T := max (M ^ (q - 1)) (R ^ q) with hTdef
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hT0 : 0 ≤ T := le_max_of_le_right (pow_nonneg hR0 _)
  have hTlt : T < M ^ q := max_lt (pow_lt_pow_right₀ hM1' (Nat.sub_lt hq one_pos))
    (pow_lt_pow_left₀ hM1 hR0 hq.ne')
  have hα' : ∀ j i, ‖α' m j i‖ ≤ 1 := fun j i => norm_sum_mul_le _ _ 1 zero_le_one (hB m) (fun l => hα l j i)
  have hβ' : ‖β' m‖ ≤ R ^ q := norm_sum_mul_le _ _ _ (pow_nonneg hR0 _) (hB m) hβ
  have hE : ‖eval x (P m)‖ ≤ T := by
    rw [hPe]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hβ'.trans (le_max_right _ _)))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hT0 fun j _ => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hT0 fun i hi => ?_
    rw [norm_mul, norm_pow]
    calc ‖α' m j i‖ * ‖x j‖ ^ p ^ i ≤ 1 * M ^ p ^ i :=
          mul_le_mul (hα' j i) (pow_le_pow_left₀ (norm_nonneg _) (hm j) _) (by positivity) zero_le_one
      _ ≤ T := by
          rw [one_mul]
          exact (pow_le_pow_right₀ hM1'.le (hlt i (Finset.mem_range.1 hi))).trans (le_max_left _ _)
  have h1 : ‖x m ^ q‖ = M ^ q := norm_pow _ _
  have hxm := hx m
  rw [add_eq_zero_iff_eq_neg] at hxm
  rw [hxm, norm_neg] at h1
  linarith

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.BoundedSolutions
