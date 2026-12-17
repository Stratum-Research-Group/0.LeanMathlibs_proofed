import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinOtherCoordinatesBounds
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeSlice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {K₀ : IntermediateField k K}

noncomputable def degreeSlice (F : MvPolynomial (Fin j) K₀) (i₀ : Fin j) (n : ℕ) : MvPolynomial (Fin j) K₀ :=
  ∑ m ∈ F.support.filter (fun m => m i₀ = n), MvPolynomial.monomial (Finsupp.erase i₀ m) (F.coeff m)

theorem eq_update_of_erase_eq {b d : Fin j →₀ ℕ} {i₀ : Fin j} {n : ℕ} (h1 : b i₀ = n) (h2 : Finsupp.erase i₀ b = d) :
    b = Finsupp.update d i₀ n := by
  classical
  ext a
  rw [Finsupp.update_apply]
  split_ifs with ha
  · subst ha
    exact h1
  · rw [← h2, Finsupp.erase_ne ha]

theorem erase_update_of_apply_eq_zero (d : Fin j →₀ ℕ) (i₀ : Fin j) (hd : d i₀ = 0) (n : ℕ) :
    Finsupp.erase i₀ (Finsupp.update d i₀ n) = d := by
  classical
  ext a
  by_cases ha : a = i₀
  · subst ha
    rw [Finsupp.erase_same, hd]
  · rw [Finsupp.erase_ne ha, Finsupp.update_apply, if_neg ha]

theorem coeff_degreeSlice (F : MvPolynomial (Fin j) K₀) (i₀ : Fin j) (n : ℕ) (d : Fin j →₀ ℕ) :
    (degreeSlice F i₀ n).coeff d = if d i₀ = 0 then F.coeff (Finsupp.update d i₀ n) else 0 := by
  classical
  unfold degreeSlice
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hd
  · by_cases hm : Finsupp.update d i₀ n ∈ F.support
    · rw [Finset.sum_eq_single (Finsupp.update d i₀ n)]
      · rw [if_pos (erase_update_of_apply_eq_zero d i₀ hd n)]
      · intro b hb hne
        rw [if_neg]
        intro he
        apply hne
        exact eq_update_of_erase_eq (Finset.mem_filter.1 hb).2 he
      · intro h
        exfalso
        apply h
        refine Finset.mem_filter.2 ⟨hm, ?_⟩
        rw [Finsupp.update_apply, if_pos rfl]
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]
      intro he
      apply hm
      rw [← eq_update_of_erase_eq (Finset.mem_filter.1 hb).2 he]
      exact (Finset.mem_filter.1 hb).1
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro he
    apply hd
    rw [← he, Finsupp.erase_same]

theorem coeff_update_ne_zero_of_coeff_degreeSlice_ne_zero {F : MvPolynomial (Fin j) K₀} {i₀ : Fin j} {n : ℕ} {m : Fin j →₀ ℕ}
    (h : (degreeSlice F i₀ n).coeff m ≠ 0) : m i₀ = 0 ∧ F.coeff (Finsupp.update m i₀ n) ≠ 0 := by
  rw [coeff_degreeSlice] at h
  split_ifs at h with hm
  · exact ⟨hm, h⟩
  · exact absurd rfl h

def degreeIn (F : MvPolynomial (Fin j) K₀) (i₀ : Fin j) : ℕ := F.support.sup (fun m => m i₀)

theorem le_degreeIn_of_coeff_ne_zero {F : MvPolynomial (Fin j) K₀} {i₀ : Fin j} {m : Fin j →₀ ℕ} (h : F.coeff m ≠ 0) :
    m i₀ ≤ degreeIn F i₀ :=
  Finset.le_sup (f := fun m : Fin j →₀ ℕ => m i₀) (MvPolynomial.mem_support_iff.2 h)

theorem monomial_eq_monomial_erase_mul_X_pow (m : Fin j →₀ ℕ) (i₀ : Fin j) (c : K₀) :
    MvPolynomial.monomial m c = MvPolynomial.monomial (Finsupp.erase i₀ m) c * MvPolynomial.X i₀ ^ (m i₀) := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
  have e : Finsupp.erase i₀ m + Finsupp.single i₀ (m i₀) = m := by
    ext a
    by_cases ha : a = i₀
    · subst ha
      simp
    · simp [Finsupp.erase_ne ha, Finsupp.single_apply, Ne.symm ha]
  rw [e]

theorem eq_sum_degreeSlice_mul_X_pow (F : MvPolynomial (Fin j) K₀) (i₀ : Fin j) :
    F = ∑ n ∈ Finset.range (degreeIn F i₀ + 1), degreeSlice F i₀ n * MvPolynomial.X i₀ ^ n := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin j →₀ ℕ => m i₀) (t := Finset.range (degreeIn F i₀ + 1))
    (fun m hm => Finset.mem_range.2 (Nat.lt_succ_of_le (le_degreeIn_of_coeff_ne_zero (MvPolynomial.mem_support_iff.1 hm))))]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold degreeSlice
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomial_eq_monomial_erase_mul_X_pow m i₀, (Finset.mem_filter.1 hm).2]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeSlice
