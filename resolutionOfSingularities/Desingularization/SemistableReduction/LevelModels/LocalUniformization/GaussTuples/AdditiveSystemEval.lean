import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.FrobeniusRelation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem pow_mul_additiveSystemEval (p D : ℕ) (hp : 0 < p) {e : ℕ} (T : Fin e → Fin e → ℕ → Ω) (x : Fin e → Ω) (u : Ω)
    (l : Fin e) : u ^ p ^ D * additiveSystemEval p D T x l =
      additiveSystemEval p D (fun l j i => T l j i * u ^ (p ^ D - p ^ i)) (fun j => x j * u) l := by
  unfold additiveSystemEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : p ^ i ≤ p ^ D := Nat.pow_le_pow_right hp (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have e1 : u ^ p ^ D = u ^ (p ^ D - p ^ i) * u ^ p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [e1, mul_pow]; ring

theorem additiveSystemEval_eq_leading_add (p D : ℕ) {e : ℕ} (T : Fin e → Fin e → ℕ → Ω) (x : Fin e → Ω) (l : Fin e) :
    additiveSystemEval p D T x l = ∑ j, T l j D * x j ^ p ^ D + ∑ j, ∑ i ∈ Finset.range D, T l j i * x j ^ p ^ i := by
  unfold additiveSystemEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ, add_comm]

theorem norm_sum_range_mul_pow_lt_one (p D : ℕ) (hp : 1 < p) {e : ℕ} (T : Fin e → Fin e → ℕ → Ω) (hT : ∀ l j i, ‖T l j i‖ ≤ 1)
    (u : Ω) (hu : ‖u‖ < 1) (x : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ 1) (l : Fin e) :
    ‖∑ j, ∑ i ∈ Finset.range D, T l j i * u ^ (p ^ D - p ^ i) * x j ^ p ^ i‖ < 1 :=
  norm_sum_lt_of_forall_lt _ _ zero_lt_one fun j _ => norm_sum_lt_of_forall_lt _ _ zero_lt_one fun i hi => by
    have hlt : p ^ i < p ^ D := Nat.pow_lt_pow_right hp (Finset.mem_range.1 hi)
    have hpos : p ^ D - p ^ i ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖u‖ ^ (p ^ D - p ^ i) < 1 := pow_lt_one₀ (norm_nonneg _) hu hpos
    have h2 : ‖x j‖ ^ p ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) (hx j)
    calc ‖T l j i‖ * ‖u‖ ^ (p ^ D - p ^ i) * ‖x j‖ ^ p ^ i ≤ 1 * ‖u‖ ^ (p ^ D - p ^ i) * 1 := by
          gcongr
          · exact hT l j i
      _ < 1 := by rw [one_mul, mul_one]; exact h1

theorem det_mem_subfield {e : ℕ} (S : Subfield Ω) (M : Matrix (Fin e) (Fin e) Ω) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (S.prod_mem fun i _ => h _ _) _

theorem inv_apply_mem_and_norm_le_one_of_norm_det_eq_one {e : ℕ} (S : Subfield Ω) (M : Matrix (Fin e) (Fin e) Ω) (h : ∀ i j, M i j ∈ S ∧ ‖M i j‖ ≤ 1)
    (hd : ‖M.det‖ = 1) : ∀ i j, M⁻¹ i j ∈ S ∧ ‖M⁻¹ i j‖ ≤ 1 := by
  classical
  intro i j
  have hd0 : M.det ≠ 0 := by intro h0; rw [h0, norm_zero] at hd; exact zero_ne_one hd
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Matrix.adjugate_apply]
  have hU : ∀ r c, (M.updateRow j (Pi.single i 1)) r c ∈ S ∧ ‖(M.updateRow j (Pi.single i 1)) r c‖ ≤ 1 := by
    intro r c
    rw [Matrix.updateRow_apply]
    split_ifs
    · by_cases hc : c = i
      · subst hc; simp
      · rw [Pi.single_eq_of_ne hc]; simp
    · exact h r c
  refine ⟨S.mul_mem (S.inv_mem (det_mem_subfield S M fun a b => (h a b).1)) (det_mem_subfield S _ fun a b => (hU a b).1), ?_⟩
  rw [norm_mul, norm_inv, hd, inv_one, one_mul]
  exact norm_det_le_one _ fun a b => (hU a b).2

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
