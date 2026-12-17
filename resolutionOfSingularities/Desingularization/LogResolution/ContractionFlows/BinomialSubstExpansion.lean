import Desingularization.LogResolution.ContractionFlows.PowNormalForm
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n p : ℕ}

lemma subst_C {c : Fin n → MvPowerSeries (Fin n) P} (_h0 : HasSubst c) (x : P) :
    subst c (C x : MvPowerSeries (Fin n) P) = C x := by
  simp

lemma X_pow_eq_sum_choose_mul_pow_smul_X_add_subst (i : Fin n) {c : Fin n → MvPowerSeries (Fin n) P} (h0 : HasSubst c)
    {r : P} (hr : r ≠ 0) (W : MvPowerSeries (Fin n) P) (a : Fin p) :
    (X i : MvPowerSeries (Fin n) P) ^ (a : ℕ) = ∑ j : Fin p,
      C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P)) * (subst c (-W)) ^ ((a : ℕ) - j) *
        (r • X i + subst c W) ^ (j : ℕ) := by
  set g : MvPowerSeries (Fin n) P := r • X i + subst c W with hg
  have hX : (X i : MvPowerSeries (Fin n) P) = C r⁻¹ * (g + -subst c W) := by
    rw [hg, smul_eq_C_mul, add_neg_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr,
      map_one, one_mul]
  have hneg : subst c (-W) = -subst c W := by
    rw [← coe_substAlgHom h0, map_neg]
  rw [hX, mul_pow, add_pow, Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun j => C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P)) * (subst c (-W)) ^ ((a : ℕ) - j) * g ^ j) p]
  have hsub : Finset.range ((a : ℕ) + 1) ⊆ Finset.range p :=
    Finset.range_subset_range.2 (Nat.succ_le_of_lt a.2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hneg, map_mul, map_pow, map_natCast]
    ring
  · intro m _ hm
    have : (a : ℕ) < m := by simp at hm; omega
    simp [Nat.choose_eq_zero_of_lt this]

theorem exists_sum_subst_mul_pow_smul_X_add_subst (i : Fin n)
    {c : Fin n → MvPowerSeries (Fin n) P} (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0)
    {r : P} (hr : r ≠ 0) {W : MvPowerSeries (Fin n) P} (hW : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs W)
    (hdec : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ A : Fin p → MvPowerSeries (Fin n) P, (∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a)) ∧
      f = ∑ a, subst c (A a) * X i ^ (a : ℕ)) (f : MvPowerSeries (Fin n) P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ∃ A : Fin p → MvPowerSeries (Fin n) P, (∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a)) ∧
      f = ∑ a, subst c (A a) * (r • X i + subst c W) ^ (a : ℕ) := by
  classical
  obtain ⟨A, hA, hfA⟩ := hdec f hf
  have h0 : HasSubst c := hasSubst_of_constantCoeff_eq_zero (fun m => (hc m).2)
  refine ⟨fun j => ∑ a : Fin p, A a * C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P)) *
    (-W) ^ ((a : ℕ) - j), fun j => ?_, ?_⟩
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ (fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hA a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hW) _))
  · rw [hfA]
    simp_rw [X_pow_eq_sum_choose_mul_pow_smul_X_add_subst i h0 hr W, Finset.mul_sum]
    have hS : ∀ j : Fin p, subst c (∑ a : Fin p, A a * C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P)) *
        (-W) ^ ((a : ℕ) - j)) = ∑ a : Fin p, subst c (A a) *
          C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P)) * (subst c (-W)) ^ ((a : ℕ) - j) := by
      intro j
      rw [← coe_substAlgHom h0, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_mul, map_mul, map_pow]
      simp only [coe_substAlgHom]
      rw [subst_C h0]
    simp_rw [hS, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution
