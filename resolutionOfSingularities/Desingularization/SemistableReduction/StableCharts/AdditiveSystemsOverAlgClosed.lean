import Desingularization.HenselianFunctions.PowerShiftEvaluation
import Desingularization.SemistableReduction.StableCharts.AdditiveSystems
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace StableToricRefinement
namespace ConjugationFamilies
namespace AdditiveSystems
variable {F : Type u} [Field F]

theorem additiveSystemEval_matrix_mul (p D : ℕ) {e : ℕ} (M : Matrix (Fin e) (Fin e) F) (A : Fin e → Fin e → ℕ → F) (x : Fin e → F)
    (l : Fin e) : additiveSystemEval p D (fun l j i => ∑ m, M l m * A m j i) x l = ∑ m, M l m * additiveSystemEval p D A x m := by
  unfold additiveSystemEval
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem totalDegree_sum_le {e' : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin e') F) {d : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact (totalDegree_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
    (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exists_additiveSystemEval_eq_of_lead_eq_one [IsAlgClosed F] (p D : ℕ) (hp : 2 ≤ p) {e : ℕ} (A : Fin e → Fin e → ℕ → F)
    (hlead : ∀ l j, A l j D = if l = j then 1 else 0) (y : Fin e → F) :
    ∃ x : Fin e → F, ∀ l, additiveSystemEval p D A x l = y l := by
  classical
  have hsplit : ∀ (x : Fin e → F) l, additiveSystemEval p D A x l =
      x l ^ p ^ D + ∑ j, ∑ i ∈ Finset.range D, A l j i * x j ^ p ^ i := by
    intro x l
    unfold additiveSystemEval
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, hlead, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  let g : Fin e → MvPolynomial (Fin e) F := fun l => ∑ j, ∑ i ∈ Finset.range D, C (A l j i) * X j ^ p ^ i
  rcases Nat.eq_zero_or_pos D with hD | hD
  · refine ⟨y, fun l => ?_⟩
    rw [hsplit, hD]; simp
  have hg : ∀ l, (g l).totalDegree < p ^ D := by
    intro l
    have hle : (g l).totalDegree ≤ p ^ (D - 1) := by
      refine totalDegree_sum_le _ _ fun j _ => totalDegree_sum_le _ _ fun i hi => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, totalDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right hp (by omega))
  obtain ⟨x, hx⟩ := Desingularization.HenselianFunctions.Stability.PowerSumForms.BoxMonomials.exists_eval_xPowAdd_eq (q := p ^ D) g hg y
  refine ⟨x, fun l => ?_⟩
  rw [hsplit, ← hx l, Desingularization.HenselianFunctions.Stability.PowerSumForms.BoxMonomials.xPowAdd]
  simp [g]

theorem additiveSystemsSolvable_of_isAlgClosed [IsAlgClosed F] (p : ℕ) (hp : 2 ≤ p) : AdditiveSystemsSolvable p F := by
  classical
  intro e D A hdet y
  let L : Matrix (Fin e) (Fin e) F := Matrix.of fun l j => A l j D
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet
  let A' : Fin e → Fin e → ℕ → F := fun l j i => ∑ m, L⁻¹ l m * A m j i
  have hlead : ∀ l j, A' l j D = if l = j then 1 else 0 := by
    intro l j
    have : (L⁻¹ * L) l j = A' l j D := by rw [Matrix.mul_apply]; rfl
    rw [← this, Matrix.nonsing_inv_mul _ hu, Matrix.one_apply]
  obtain ⟨x, hx⟩ := exists_additiveSystemEval_eq_of_lead_eq_one p D hp A' hlead (L⁻¹.mulVec y)
  refine ⟨x, fun l => ?_⟩
  have hA : A = fun m j i => ∑ l', L m l' * A' l' j i := by
    funext m j i
    simp only [A', Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ l', L m l' * L⁻¹ l' k = (L * L⁻¹) m k := fun k => by rw [Matrix.mul_apply]
    simp only [← Finset.sum_mul, this, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hA, additiveSystemEval_matrix_mul]
  simp only [hx]
  rw [show ∑ m, L l m * L⁻¹.mulVec y m = (L.mulVec (L⁻¹.mulVec y)) l from rfl, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

end AdditiveSystems
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
