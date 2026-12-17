import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TransitionMatrix
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

def algebraVariable (U : UnitData k p η j) (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma norm_approxRoot_le (a : Fin U.M) : ‖U.x a‖ ≤ 1 := (U.aff.1 a).2

lemma liftedApproxRoot_eq (a : Fin U.M) : algebraVariable U a = ∑ l, residueAlgebra (algebraOverResidueField U a l) * ⟨η (U.h l), U.hL _⟩ :=
  Subtype.ext (by simp [algebraVariable, residueAlgebra, algebraOverResidueField, U.x_eq])

lemma derivation_extensionField_mem (g : U.K') (n : ℕ) : PowerSeries.coeff n (B.ψ (residueAlgebra g)) ∈ U.K' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [B.zero]; exact g.2
  · exact (B.base (residueAlgebra g) g.2 n hn).1

lemma derivation_residueConst_zero {g : U.K'} (hg : (g : P) = 0) (n : ℕ) : PowerSeries.coeff n (B.ψ (residueAlgebra g)) = 0 := by
  have : residueAlgebra g = 0 := Subtype.ext hg
  rw [this, shiftMap_zero_coeff]

noncomputable def coefficientMatrix (n : ℕ) (a m : Fin U.M) : P :=
  ∑ l, PowerSeries.coeff n (B.ψ (residueAlgebra (algebraOverResidueField U a l))) * boundedModule U l m

lemma derivation_approxRoot (n : ℕ) (a : Fin U.M) : PowerSeries.coeff n (B.ψ (algebraVariable U a)) = ∑ m, coefficientMatrix B n a m * U.x m := by
  rw [liftedApproxRoot_eq, map_sum, map_sum]
  simp_rw [map_mul, B.invariant, PowerSeries.coeff_mul_C, correctionFactor_spec, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [coefficientMatrix, Finset.sum_mul, mul_assoc]

lemma correctionMatrix_mem (n : ℕ) (a m : Fin U.M) : coefficientMatrix B n a m ∈ U.K' :=
  sum_mem fun l _ => mul_mem (derivation_extensionField_mem B _ n) (transitionMatrix_mem U l m)

lemma correctionMatrix_norm (n : ℕ) (a m : Fin U.M) : ‖coefficientMatrix B n a m‖ ≤ 1 := by
  refine (U.orth (fun m => coefficientMatrix B n a m) (fun m => correctionMatrix_mem B n a m) m).trans ?_
  rw [← derivation_approxRoot]
  exact (norm_derivation_le B n _).trans (norm_approxRoot_le a)

lemma correctionMatrix_upperTriangular (n : ℕ) (a m : Fin U.M) (h : a < m) : coefficientMatrix B n a m = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge a l with hal | hla
  · rw [derivation_residueConst_zero B (U.tri a l hal), zero_mul]
  · rw [transitionMatrix_upperTriangular U l m (lt_of_le_of_lt hla h), mul_zero]

lemma correctionMatrix_zero (a m : Fin U.M) : coefficientMatrix B 0 a m = if a = m then 1 else 0 := by
  rw [← mul_transitionMatrix]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [B.zero]; rfl

lemma correctionMatrix_diag (n : ℕ) (hn : 0 < n) (a : Fin U.M) : coefficientMatrix B n a a = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_trichotomy a l with hal | rfl | hla
  · rw [derivation_residueConst_zero B (U.tri a l hal), zero_mul]
  · rw [derivation_basePolynomial B _ (U.diag a).1 n hn, zero_mul]
  · rw [transitionMatrix_upperTriangular U l a hla, mul_zero]

noncomputable def coefficientMatrixField (n : ℕ) (a m : Fin U.M) : U.K' := ⟨coefficientMatrix B n a m, correctionMatrix_mem B n a m⟩

lemma liftedDerivation_liftedApproxRoot (n : ℕ) (a : Fin U.M) : algebraDerivation B n (algebraVariable U a) = ∑ m, residueAlgebra (coefficientMatrixField B n a m) * algebraVariable U m :=
  Subtype.ext (by rw [liftedDerivation_coe, derivation_approxRoot]; simp [residueAlgebra, coefficientMatrixField, algebraVariable])

lemma correctionMatrix_iterate (i j' : ℕ) (a r : Fin U.M) :
    ‖∑ m, coefficientMatrix B j' a m * coefficientMatrix B i m r - ((i + j').choose i : P) * coefficientMatrix B (i + j') a r‖ < 1 := by
  set Err : P := ∑ m, ∑ t ∈ Finset.range i, PowerSeries.coeff (t + 1) (B.ψ (residueAlgebra (coefficientMatrixField B j' a m))) *
    PowerSeries.coeff (i - (t + 1)) (B.ψ (algebraVariable U m))
  have hErr : ‖Err‖ < 1 := by
    refine norm_sum_lt _ _ one_pos fun m _ => norm_sum_lt _ _ one_pos fun t _ => ?_
    rw [norm_mul]
    calc _ ≤ ‖PowerSeries.coeff (t + 1) (B.ψ (residueAlgebra (coefficientMatrixField B j' a m)))‖ * 1 :=
          mul_le_mul_of_nonneg_left ((norm_derivation_le B _ _).trans (norm_approxRoot_le m)) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact norm_derivation_extensionField_lt B _ (correctionMatrix_norm B j' a m) _ t.succ_pos
  have E1 : PowerSeries.coeff i (B.ψ (algebraDerivation B j' (algebraVariable U a))) =
      ((i + j').choose i : P) * ∑ r, coefficientMatrix B (i + j') a r * U.x r := by
    rw [coeff_shiftMap_liftedDerivation, derivation_approxRoot]
  have E2 : PowerSeries.coeff i (B.ψ (algebraDerivation B j' (algebraVariable U a))) =
      Err + ∑ r, (∑ m, coefficientMatrix B j' a m * coefficientMatrix B i m r) * U.x r := by
    rw [liftedDerivation_liftedApproxRoot, map_sum, map_sum]
    simp_rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [B.zero, Nat.sub_zero, derivation_approxRoot, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [residueAlgebra, coefficientMatrixField]; ring
  have key : ∑ r, (∑ m, coefficientMatrix B j' a m * coefficientMatrix B i m r - ((i + j').choose i : P) * coefficientMatrix B (i + j') a r) *
      U.x r = -Err := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← E1, E2]; ring
  refine lt_of_le_of_lt (U.orth (fun r => ∑ m, coefficientMatrix B j' a m * coefficientMatrix B i m r -
    ((i + j').choose i : P) * coefficientMatrix B (i + j') a r) (fun r => ?_) r) ?_
  · exact sub_mem (sum_mem fun m _ => mul_mem (correctionMatrix_mem B _ _ _) (correctionMatrix_mem B _ _ _))
      (mul_mem (natCast_mem _ _) (correctionMatrix_mem B _ _ _))
  · rw [key, norm_neg]; exact hErr

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
