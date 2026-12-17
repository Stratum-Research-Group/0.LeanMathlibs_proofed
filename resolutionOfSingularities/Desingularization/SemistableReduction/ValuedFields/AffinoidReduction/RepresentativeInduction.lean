import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RestrictedRepresentative
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → GlobalFrames.series m F} (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (τ l))
  {b : ι → GlobalFrames.series m F} (hb : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (b u))
include hτ hτR hb

lemma representative_pow {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, representative τ b θ (X l * b u)) (l : Fin m)
    {g : GlobalFrames.series m F} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hr : representative τ b θ g) (n : ℕ) : representative τ b θ (X l ^ n * g) := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact representative_X hτ hτR hb hθ hstep (isRestricted_pow_mul l hg n) ih l

lemma representative_monomial {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, representative τ b θ (X l * b u))
    (h1 : representative τ b θ 1) (J : Fin m →₀ ℕ) : representative τ b θ (MvPowerSeries.monomial J (1 : F)) := by
  induction J using Finsupp.induction with
  | zero => simpa using h1
  | single_add a n f _ _ ih =>
    have : (MvPowerSeries.monomial (Finsupp.single a n + f) (1 : F) : GlobalFrames.series m F) = X a ^ n * MvPowerSeries.monomial f 1 := by
      rw [X_pow_eq, monomial_mul_monomial, one_mul]
    rw [this]
    exact representative_pow hτ hτR hb hθ hstep a (isRestricted_monomial f 1) ih n

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → GlobalFrames.series m F} (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (τ l))
  {b : ι → GlobalFrames.series m F} (hb : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (b u))

omit [CompleteSpace F] in
lemma coe_eq_sum (p : MvPolynomial (Fin m) F) :
    (p : GlobalFrames.series m F) = ∑ J ∈ p.support, p.coeff J • (MvPowerSeries.monomial J (1 : F) : GlobalFrames.series m F) := by
  classical
  ext I
  rw [MvPolynomial.coeff_coe, map_sum]
  simp only [map_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.1 h

include hτ hτR hb

lemma representative_induction {θ : ℝ} (hθ : 0 < θ) (hmono : ∀ J, representative τ b θ (MvPowerSeries.monomial J (1 : F)))
    {f : GlobalFrames.series m F} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    ∃ c : ι → GlobalFrames.series m F, (∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c u) ∧ supNorm (c u) ≤ supNorm f) ∧
      supNorm (f - ∑ u, GlobalFrames.comparison τ (c u) * b u) ≤ θ * supNorm f := by
  classical
  by_cases h0 : supNorm f = 0
  · refine ⟨0, fun u => ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_zero, by simp [supNorm_zero, h0]⟩, ?_⟩
    rw [eq_zero_of_supNorm_eq_zero (restricted_bound hf) h0]; simp [comp_zero, supNorm_zero, h0]
  have hpos : 0 < supNorm f := lt_of_le_of_ne (supNorm_nonneg f) (Ne.symm h0)
  obtain ⟨p, hp1, hp2⟩ := exists_polynomial_approx hf (mul_pos hθ hpos)
  choose d hd he using hmono
  have hpc : ∀ J, ‖p.coeff J‖ ≤ supNorm f := fun J => by
    have := hp2 J; rw [MvPolynomial.coeff_coe] at this; exact this.trans (norm_coeff_le_supNorm (restricted_bound hf) J)
  refine ⟨fun u => ∑ J ∈ p.support, p.coeff J • d J u,
    fun u => ⟨isRestricted_sum _ _ fun J _ => isRestricted_smul _ (hd J u).1, ?_⟩, ?_⟩
  · refine supNorm_sum_le _ _ (supNorm_nonneg f) (fun J _ => hasBoundedCoeffs_smul _ (restricted_bound (hd J u).1)) fun J _ => ?_
    rw [supNorm_smul _ (restricted_bound (hd J u).1)]
    nlinarith [(hd J u).2, norm_nonneg (p.coeff J), supNorm_nonneg (d J u), hpc J]
  · set S : (Fin m →₀ ℕ) → GlobalFrames.series m F := fun J => ∑ u, GlobalFrames.comparison τ (d J u) * b u with hS
    have hc : ∀ u, GlobalFrames.comparison τ (∑ J ∈ p.support, p.coeff J • d J u) =
        ∑ J ∈ p.support, p.coeff J • GlobalFrames.comparison τ (d J u) := fun u => by
      rw [comp_sum hτ _ _ fun J _ => isRestricted_smul _ (hd J u).1]
      exact Finset.sum_congr rfl fun J _ => comp_smul _ _ _
    have hsum : ∑ u, GlobalFrames.comparison τ (∑ J ∈ p.support, p.coeff J • d J u) * b u =
        ∑ J ∈ p.support, p.coeff J • S J := by
      simp_rw [hc, Finset.sum_mul, smul_mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => by rw [hS, Finset.smul_sum]
    have key : f - ∑ u, GlobalFrames.comparison τ (∑ J ∈ p.support, p.coeff J • d J u) * b u =
        (f - (p : GlobalFrames.series m F)) + ∑ J ∈ p.support, p.coeff J • ((MvPowerSeries.monomial J (1 : F) : GlobalFrames.series m F) - S J) := by
      rw [hsum, coe_eq_sum p]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [key]
    have hE : ∀ J, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted ((MvPowerSeries.monomial J (1 : F) : GlobalFrames.series m F) - S J) := fun J =>
      isRestricted_sub (isRestricted_monomial J 1) (isRestricted_representative hτ hτR hb _ fun u => (hd J u).1)
    refine (supNorm_add_le (restricted_bound (isRestricted_sub hf (isRestricted_coe p)))
      (hasBoundedCoeffs_sum _ _ fun J _ => hasBoundedCoeffs_smul _ (restricted_bound (hE J)))).trans (max_le ?_ ?_)
    · exact supNorm_le (mul_pos hθ hpos).le fun I => (hp1 I).le
    · refine supNorm_sum_le _ _ (mul_pos hθ hpos).le (fun J _ => hasBoundedCoeffs_smul _ (restricted_bound (hE J))) fun J _ => ?_
      rw [supNorm_smul _ (restricted_bound (hE J))]
      have := he J
      nlinarith [norm_nonneg (p.coeff J), supNorm_nonneg ((MvPowerSeries.monomial J (1 : F) : GlobalFrames.series m F) - S J), hpc J]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField
