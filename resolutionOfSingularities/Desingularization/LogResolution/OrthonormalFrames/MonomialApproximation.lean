import Desingularization.LogResolution.OrthonormalFrames.ApproximateRepresentation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u))
include hτ hτR hb

lemma isApproxRepresented_X_pow_mul {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, IsApproxRepresented τ b θ (X l * b u)) (l : Fin m)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hr : IsApproxRepresented τ b θ g) (n : ℕ) : IsApproxRepresented τ b θ (X l ^ n * g) := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact isApproxRepresented_X_mul hτ hτR hb hθ hstep (isRestricted_X_pow_mul l hg n) ih l

lemma isApproxRepresented_monomial {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, IsApproxRepresented τ b θ (X l * b u))
    (h1 : IsApproxRepresented τ b θ 1) (J : Fin m →₀ ℕ) : IsApproxRepresented τ b θ (monomial J (1 : F)) := by
  induction J using Finsupp.induction with
  | zero => simpa using h1
  | single_add a n f _ _ ih =>
    have : (monomial (Finsupp.single a n + f) (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = X a ^ n * monomial f 1 := by
      rw [X_pow_eq, monomial_mul_monomial, one_mul]
    rw [this]
    exact isApproxRepresented_X_pow_mul hτ hτR hb hθ hstep a (isRestricted_monomial f 1) ih n

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u))

omit [CompleteSpace F] in
lemma coe_eq_sum_monomial (p : MvPolynomial (Fin m) F) :
    (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ J ∈ p.support, p.coeff J • (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) := by
  classical
  ext I
  rw [MvPolynomial.coeff_coe, map_sum]
  simp only [map_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.1 h

include hτ hτR hb

lemma exists_approx_sum_comp_mul {θ : ℝ} (hθ : 0 < θ) (hmono : ∀ J, IsApproxRepresented τ b θ (monomial J (1 : F)))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, (∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c u) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u) ≤ θ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  by_cases h0 : Desingularization.NonarchimedeanAnalysis.supNorm f = 0
  · refine ⟨0, fun u => ⟨Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero, by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, h0]⟩, ?_⟩
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_of_isRestricted hf) h0]; simp [comp_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, h0]
  have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm f := lt_of_le_of_ne (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (Ne.symm h0)
  obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_norm_coeff_sub_lt hf (mul_pos hθ hpos)
  choose d hd he using hmono
  have hpc : ∀ J, ‖p.coeff J‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := fun J => by
    have := hp2 J; rw [MvPolynomial.coeff_coe] at this; exact this.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) J)
  refine ⟨fun u => ∑ J ∈ p.support, p.coeff J • d J u,
    fun u => ⟨isRestricted_sum _ _ fun J _ => isRestricted_smul _ (hd J u).1, ?_⟩, ?_⟩
  · refine supNorm_sum_le _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isRestricted (hd J u).1)) fun J _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (hd J u).1)]
    nlinarith [(hd J u).2, norm_nonneg (p.coeff J), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (d J u), hpc J]
  · set S : (Fin m →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun J => ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d J u) * b u with hS
    have hc : ∀ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ J ∈ p.support, p.coeff J • d J u) =
        ∑ J ∈ p.support, p.coeff J • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d J u) := fun u => by
      rw [comp_sum hτ _ _ fun J _ => isRestricted_smul _ (hd J u).1]
      exact Finset.sum_congr rfl fun J _ => comp_smul _ _ _
    have hsum : ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ J ∈ p.support, p.coeff J • d J u) * b u =
        ∑ J ∈ p.support, p.coeff J • S J := by
      simp_rw [hc, Finset.sum_mul, smul_mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => by rw [hS, Finset.smul_sum]
    have key : f - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ J ∈ p.support, p.coeff J • d J u) * b u =
        (f - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) + ∑ J ∈ p.support, p.coeff J • ((monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - S J) := by
      rw [hsum, coe_eq_sum_monomial p]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [key]
    have hE : ∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted ((monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - S J) := fun J =>
      isRestricted_sub (isRestricted_monomial J 1) (isRestricted_sum_comp_mul hτ hτR hb _ fun u => (hd J u).1)
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_of_isRestricted (isRestricted_sub hf (isRestricted_coe p)))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isRestricted (hE J)))).trans (max_le ?_ ?_)
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_pos hθ hpos).le fun I => (hp1 I).le
    · refine supNorm_sum_le _ _ (mul_pos hθ hpos).le (fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isRestricted (hE J))) fun J _ => ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (hE J))]
      have := he J
      nlinarith [norm_nonneg (p.coeff J), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg ((monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - S J), hpc J]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation
