import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameBoundedSeries
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
universe u
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_eval_le_one {F : Polynomial Ω} (hc : ∀ i, ‖F.coeff i‖ ≤ 1) {t : Ω} (ht : ‖t‖ ≤ 1) :
    ‖F.eval t‖ ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hc i) (by positivity) (pow_le_one₀ (norm_nonneg _) ht)

theorem norm_taylor_coeff_le_one {F : Polynomial Ω} (hc : ∀ i, ‖F.coeff i‖ ≤ 1) {t : Ω} (ht : ‖t‖ ≤ 1) (n : ℕ) :
    ‖(Polynomial.taylor t F).coeff n‖ ≤ 1 := by
  rw [Polynomial.taylor_coeff]
  refine norm_eval_le_one (fun i => ?_) ht
  rw [Polynomial.hasseDeriv_coeff, norm_mul]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one Ω _) (norm_nonneg _) (hc _)

theorem eq_of_eval_eq_zero_of_norm_sub_lt_one {F : Polynomial Ω} (hc : ∀ i, ‖F.coeff i‖ ≤ 1) {t₁ t₂ : Ω} (h1 : ‖t₁‖ ≤ 1)
    (hr1 : F.eval t₁ = 0) (hr2 : F.eval t₂ = 0) (hd : ‖(Polynomial.derivative F).eval t₁‖ = 1)
    (hlt : ‖t₂ - t₁‖ < 1) : t₂ = t₁ := by
  by_contra hne
  have hh : 0 < ‖t₂ - t₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set h := t₂ - t₁ with hdef
  set T := Polynomial.taylor t₁ F
  have hT := norm_taylor_coeff_le_one hc h1
  have h0 : T.coeff 0 = 0 := by rw [Polynomial.taylor_coeff_zero, hr1]
  have h1' : T.coeff 1 = (Polynomial.derivative F).eval t₁ := Polynomial.taylor_coeff_one _ _
  have hev : T.eval h = 0 := by rw [Polynomial.taylor_eval, hdef, sub_add_cancel, hr2]
  rw [Polynomial.eval_eq_sum_range' (n := T.natDegree + 2) (by omega), Finset.sum_range_succ',
    Finset.sum_range_succ', h0, zero_mul, add_zero, pow_one] at hev
  have htail : ‖∑ i ∈ Finset.range T.natDegree, T.coeff (i + 1 + 1) * h ^ (i + 1 + 1)‖ ≤ ‖h‖ ^ 2 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (by positivity) (hT _)).trans ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) hlt.le (by omega)
  have hlin : T.coeff 1 * h = -∑ i ∈ Finset.range T.natDegree, T.coeff (i + 1 + 1) * h ^ (i + 1 + 1) := by
    linear_combination hev
  have : ‖h‖ ≤ ‖h‖ ^ 2 := by
    have := congrArg norm hlin
    rw [norm_neg, norm_mul, h1', hd, one_mul] at this
    exact this.le.trans htail
  nlinarith

theorem eval_mem_subalgebra {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (B : Subalgebra R A)
    {q : Polynomial A} (hq : ∀ i, q.coeff i ∈ B) {x : A} (hx : x ∈ B) : q.eval x ∈ B := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hq i) (Subalgebra.pow_mem _ hx _)

theorem derivative_eval_mem_subalgebra {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (B : Subalgebra R A)
    {q : Polynomial A} (hq : ∀ i, q.coeff i ∈ B) {x : A} (hx : x ∈ B) : (Polynomial.derivative q).eval x ∈ B := by
  refine eval_mem_subalgebra B (fun i => ?_) hx
  rw [Polynomial.coeff_derivative]
  exact Subalgebra.mul_mem _ (hq _) (by exact_mod_cast Subalgebra.natCast_mem B (i + 1))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
