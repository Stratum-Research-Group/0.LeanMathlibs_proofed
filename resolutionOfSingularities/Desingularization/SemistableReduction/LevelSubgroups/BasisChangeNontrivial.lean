import Desingularization.SemistableReduction.LevelSubgroups.BasisChangeMatrix
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} (B : FormalGaFlow U)

lemma exists_evalFrame_approx_axisCoord : ∃ G₀ : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), ‖(evalFrame U G₀ : P) - B.b‖ < 1 := by
  classical
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete U.big.sph
  obtain ⟨F, c, hc, hb⟩ := ResidueAction.exists_monomial_approx_of_isAffinoidPresentation U.K' U.AA U.x U.aff B.b B.b.2 (1 / 2) (by norm_num)
  have hc1 : ∀ K, ‖c K‖ ≤ 1 := fun K => (hc K).2.trans B.b_le
  let o : (Fin U.M →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K' := fun K => ⟨⟨c K, (hc K).1⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hc1 K)⟩
  refine ⟨∑ K ∈ F, monomial K (o K), ?_⟩
  have e : (evalFrame U (∑ K ∈ F, monomial K (o K)) : P) = ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval U.x K := by
    rw [coe_evalFrame, eval₂_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [eval₂_monomial]; rfl
  rw [e, ← norm_neg, neg_sub]
  exact lt_of_le_of_lt hb (by norm_num)

variable (N : ℕ) (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1)
  (F : WeightEchelonBasis U.I (reducedKernelSubalgebra B N hι)) (Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
  (hΘ : ∀ i, UnipotentFrames.linearSubst (reducedDerivationMatrix B) (map PowerSeries.C (F.y i)) -
    ∑ i', C (Θ i i') * map PowerSeries.C (F.y i') ∈ U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))))

include hΘ in
lemma basisChangeMatrix_ne_one : Θ ≠ 1 := by
  intro h1
  set J := U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))
  have hy : ∀ i, UnipotentFrames.linearSubst (reducedDerivationMatrix B) (map PowerSeries.C (F.y i)) - map PowerSeries.C (F.y i) ∈ J := by
    intro i
    have := hΘ i
    rw [h1] at this
    simpa [Matrix.one_apply, apply_ite] using this
  have hsC : ∀ t, UnipotentFrames.linearSubst (reducedDerivationMatrix B) (C t) = C t := fun t => by simp [UnipotentFrames.linearSubst, algebraMap_eq]
  let φ1 : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') →+* _ :=
    (Ideal.Quotient.mk J).comp ((UnipotentFrames.linearSubst (reducedDerivationMatrix B)).toRingHom.comp (map PowerSeries.C))
  let φ2 : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') →+* _ := (Ideal.Quotient.mk J).comp (map PowerSeries.C)
  have hagree : φ1.comp (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y).toRingHom = φ2.comp (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [φ1, φ2, hsC, algebraMap_eq]
    · simp only [φ1, φ2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        AlgHom.coe_toRingHom]
      exact Ideal.Quotient.eq.2 (hy i)
  have hI1 : ∀ g ∈ U.I, φ1 g = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 (linearSubst_mem_map_residueIdeal B g hg)
  have hI2 : ∀ g ∈ U.I, φ2 g = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hg)
  have hCb : ∀ G ∈ reducedKernelSubalgebra B N hι, UnipotentFrames.linearSubst (reducedDerivationMatrix B) (map PowerSeries.C G) - map PowerSeries.C G ∈ J := by
    intro G hG
    obtain ⟨Q, hQ⟩ := F.gen G hG
    have e1 : φ1 G = φ1 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) := by rw [← sub_eq_zero, ← map_sub]; exact hI1 _ hQ
    have e2 : φ2 G = φ2 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) := by rw [← sub_eq_zero, ← map_sub]; exact hI2 _ hQ
    have e3 : φ1 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) = φ2 (aeval (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') F.y Q) := congrArg (fun f => f Q) hagree
    exact Ideal.Quotient.eq.1 (e1.trans (e3.trans e2.symm))
  obtain ⟨G₀, hG₀⟩ := exists_evalFrame_approx_axisCoord B
  have hq0 : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hmem : map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) (G₀ ^ p ^ N) ∈ reducedKernelSubalgebra B N hι := by
    refine (map_residue_mem_reducedKernelSubalgebra_iff B N hι _).2 ⟨(B.b : P) ^ p ^ N, pow_mem_kernelSubring B N B.b, ?_⟩
    rw [map_pow, SubmonoidClass.coe_pow, ← sub_pow_char_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hG₀ hq0.ne'
  have h2 := powerSeriesCoeffMap_mem_of_mem_map U.I (p ^ N) (hCb _ hmem)
  rw [map_sub, powerSeriesCoeffMap_map_C, if_neg hq0.ne', sub_zero, ← map_residue_powerSeriesCoeffMap_linearSubst, map_residue_mem_residueIdeal_iff] at h2
  have h3 := norm_coeff_flow_evalFrame_sub_lt_one B (G₀ ^ p ^ N) (p ^ N)
  have h4 : PowerSeries.coeff (p ^ N) (B.ψ (evalFrame U (G₀ ^ p ^ N))) =
      (PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N := by
    rw [map_pow, map_pow, coeff_pow_prime_pow_eq_coeff_one_pow]
  have h5 : ‖PowerSeries.coeff 1 (B.ψ (evalFrame U G₀)) - 1‖ < 1 := by
    have hb1 : PowerSeries.coeff 1 (B.ψ B.b) = 1 := by rw [B.b_mov]; simp
    rw [← hb1]; exact lt_of_le_of_lt (norm_coeff_flow_sub_le B 1 _ B.b) hG₀
  have h6 : ‖(PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N - 1‖ < 1 := by
    rw [show (1 : P) = 1 ^ p ^ N from (one_pow _).symm, ← sub_pow_char_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h5 hq0.ne'
  rw [h4] at h3
  have h7 : ‖(PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N‖ < 1 := by
    have e : (PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N =
        ((PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N -
          (evalFrame U (powerSeriesCoeffMap (p ^ N) (UnipotentFrames.linearSubst (derivationMatrixPowerSeries B) (map PowerSeries.C (G₀ ^ p ^ N)))) : P)) +
        (evalFrame U (powerSeriesCoeffMap (p ^ N) (UnipotentFrames.linearSubst (derivationMatrixPowerSeries B) (map PowerSeries.C (G₀ ^ p ^ N)))) : P) := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 h2)
  have h8 : ‖(1 : P)‖ < 1 := by
    have e : (1 : P) = (PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N -
        ((PowerSeries.coeff 1 (B.ψ (evalFrame U G₀))) ^ p ^ N - 1) := by ring
    rw [e]; exact lt_of_le_of_lt (norm_sub_le_max_norm_norm _ _) (max_lt h7 h6)
  rw [norm_one] at h8
  exact lt_irrefl _ h8

end

end Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel
