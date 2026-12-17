import Desingularization.SemistableReduction.LevelSubgroups.BoundedCloseToInclusionExtension
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_common_degree_integral_relation {M : ℕ} (CC : Subring P) (x : Fin M → P)
    (hint : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ CC ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (x a) = 0) :
    ∃ (D' : ℕ) (a₀ : Fin (M * (D' + 1)) → P), (∀ ν, a₀ ν ∈ CC ∧ ‖a₀ ν‖ ≤ 1) ∧
      ∀ a, x a ^ (D' + 1) = ∑ i : Fin (D' + 1), a₀ (finProdFinEquiv (a, i)) * x a ^ (i : ℕ) := by
  classical
  choose f hmon hcoef hroot using hint
  set D' := Finset.univ.sup fun a => (f a).natDegree
  have hdle : ∀ a, (f a).natDegree ≤ D' + 1 := fun a =>
    (Finset.le_sup (f := fun a => (f a).natDegree) (Finset.mem_univ a)).trans (Nat.le_succ _)
  let g : Fin M → Polynomial P := fun a => Polynomial.X ^ (D' + 1 - (f a).natDegree) * f a
  have hgm : ∀ a, (g a).Monic := fun a => (Polynomial.monic_X_pow _).mul (hmon a)
  have hgd : ∀ a, (g a).natDegree = D' + 1 := fun a => by
    rw [(Polynomial.monic_X_pow _).natDegree_mul (hmon a), Polynomial.natDegree_X_pow]
    have := hdle a
    omega
  have hgr : ∀ a, (g a).eval (x a) = 0 := fun a => by simp [g, hroot a]
  have hgc : ∀ a i, (g a).coeff i ∈ CC ∧ ‖(g a).coeff i‖ ≤ 1 := fun a i => by
    simp only [g, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hcoef a _
    · simp [CC.zero_mem]
  let a₀ : Fin (M * (D' + 1)) → P := fun ν =>
    -(g (finProdFinEquiv.symm ν).1).coeff (finProdFinEquiv.symm ν).2
  refine ⟨D', a₀, fun ν => ⟨CC.neg_mem (hgc _ _).1, by rw [norm_neg]; exact (hgc _ _).2⟩,
    fun a => ?_⟩
  have h := pow_natDegree_add_sum_eq_zero_of_eval_eq_zero (hgm a) (hgr a)
  rw [hgd a] at h
  simp only [a₀, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => -(g a).coeff i * x a ^ i)]
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h

end Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
