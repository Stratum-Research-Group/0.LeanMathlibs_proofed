import Desingularization.SemistableReduction.LevelSubgroups.LinearSubstReduction
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {P : Type u} [CommRing P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma coeff_pow_prime_pow_eq_coeff_one_pow (f : PowerSeries P) (N : ℕ) :
    PowerSeries.coeff (p ^ N) (f ^ p ^ N) = (PowerSeries.coeff 1 f) ^ p ^ N := by
  have hq : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
  rw [add_pow_char_pow, mul_pow, map_add, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    ← map_pow PowerSeries.C, PowerSeries.coeff_C, if_neg hq, add_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} (B : FormalGaFlow U)

variable (N : ℕ) (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1)
  (F : WeightEchelonBasis U.I (reducedKernelSubalgebra B N hι)) (Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
  (hΘ : ∀ i, UnipotentFrames.linearSubst (reducedDerivationMatrix B) (map PowerSeries.C (F.y i)) -
    ∑ i', C (Θ i i') * map PowerSeries.C (F.y i') ∈ U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))))

include hΘ in
lemma powerSeriesCoeffMap_linearSubst_basis_sub_mem_residueIdeal (i : Fin F.m) (n : ℕ) :
    powerSeriesCoeffMap n (UnipotentFrames.linearSubst (reducedDerivationMatrix B) (map PowerSeries.C (F.y i))) -
      ∑ i', C (PowerSeries.coeff n (Θ i i')) * F.y i' ∈ U.I := by
  have := powerSeriesCoeffMap_mem_of_mem_map U.I n (hΘ i)
  rwa [map_sub, map_sum, Finset.sum_congr rfl fun i' _ => powerSeriesCoeffMap_C_mul_map_C n (Θ i i') (F.y i')] at this

include hΘ in
lemma basisChangeMatrix_map_coeff_zero : Θ.map (PowerSeries.coeff 0) = 1 := by
  ext i i'
  have h := powerSeriesCoeffMap_linearSubst_basis_sub_mem_residueIdeal B N hι F Θ hΘ i 0
  rw [powerSeriesCoeffMap_zero_linearSubst _ (reducedDerivationMatrix_coeff_zero B)] at h
  have hyi : F.y i = ∑ i'', C (if i = i'' then (1 : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') else 0) * F.y i'' := by
    simp [apply_ite C]
  rw [hyi, ← Finset.sum_sub_distrib] at h
  simp_rw [← sub_mul, ← map_sub] at h
  have := congrFun (eq_zero_of_sum_C_mul_basis_mem F _ h) i'
  rw [Matrix.map_apply, Matrix.one_apply]
  simp only [Pi.zero_apply, sub_eq_zero] at this
  rw [← this]

include hΘ in
lemma prime_pow_dvd_of_coeff_basisChangeMatrix_ne_zero (i i' : Fin F.m) (n : ℕ) (hn : PowerSeries.coeff n (Θ i i') ≠ 0) : p ^ N ∣ n := by
  by_contra hdvd
  have h1 := (powerSeriesCoeffMap_linearSubst_mem_reducedKernelSubalgebra B N hι (F.y i) (F.mem i) n).2 hdvd
  have h := powerSeriesCoeffMap_linearSubst_basis_sub_mem_residueIdeal B N hι F Θ hΘ i n
  have h2 : ∑ i'', C (PowerSeries.coeff n (Θ i i'')) * F.y i'' ∈ U.I := by
    have := U.I.sub_mem h1 h
    rwa [sub_sub_cancel] at this
  exact hn (congrFun (eq_zero_of_sum_C_mul_basis_mem F _ h2) i')

end

end Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel
