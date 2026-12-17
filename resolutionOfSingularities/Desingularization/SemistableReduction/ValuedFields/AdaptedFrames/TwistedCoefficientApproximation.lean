import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TwistedCoefficients
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

lemma exists_coeff_approx : ∃ G₀ : MvPolynomial (Fin U.M) (stalk U.K'), ‖(algebraEvaluation U G₀ : P) - B.b‖ < 1 := by
  classical
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete U.big.sph
  obtain ⟨F, c, hc, hb⟩ := LogarithmicDerivation.affine_approx U.K' U.AA U.x U.aff B.b B.b.2 (1 / 2) (by norm_num)
  have hc1 : ∀ K, ‖c K‖ ≤ 1 := fun K => (hc K).2.trans B.b_le
  let o : (Fin U.M →₀ ℕ) → stalk U.K' := fun K => ⟨⟨c K, (hc K).1⟩, mem_integers.2 (hc1 K)⟩
  refine ⟨∑ K ∈ F, MvPolynomial.monomial K (o K), ?_⟩
  have e : (algebraEvaluation U (∑ K ∈ F, MvPolynomial.monomial K (o K)) : P) = ∑ K ∈ F, c K * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial U.x K := by
    rw [evaluation_coe, eval₂_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [eval₂_monomial]; rfl
  rw [e, ← norm_neg, neg_sub]
  exact lt_of_le_of_lt hb (by norm_num)

variable (N : ℕ) (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)
  (F : CoordinateFrame U.I (coefficientBounds B N hι)) (Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (residue U.K')))
  (hΘ : ∀ i, DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C (F.y i)) -
    ∑ i', C (Θ i i') * map PowerSeries.C (F.y i') ∈ U.I.map (map (PowerSeries.C (R := residue U.K'))))

include hΘ in
lemma twist_ne_one : Θ ≠ 1 := by
  intro h1
  set J := U.I.map (map (PowerSeries.C (R := residue U.K')))
  have hy : ∀ i, DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C (F.y i)) - map PowerSeries.C (F.y i) ∈ J := by
    intro i
    have := hΘ i
    rw [h1] at this
    simpa [Matrix.one_apply, apply_ite] using this
  have hsC : ∀ t, DimensionThree.substitution (residueSubstitution B) (C t) = C t := fun t => by simp [DimensionThree.substitution, algebraMap_eq]
  let φ1 : MvPolynomial (Fin U.M) (residue U.K') →+* _ :=
    (Ideal.Quotient.mk J).comp ((DimensionThree.substitution (residueSubstitution B)).toRingHom.comp (map PowerSeries.C))
  let φ2 : MvPolynomial (Fin U.M) (residue U.K') →+* _ := (Ideal.Quotient.mk J).comp (map PowerSeries.C)
  have hagree : φ1.comp (aeval (R := residue U.K') F.y).toRingHom = φ2.comp (aeval (R := residue U.K') F.y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [φ1, φ2, hsC, algebraMap_eq]
    · simp only [φ1, φ2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        AlgHom.coe_toRingHom]
      exact Ideal.Quotient.eq.2 (hy i)
  have hI1 : ∀ g ∈ U.I, φ1 g = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 (substitution_mem_map_ideal B g hg)
  have hI2 : ∀ g ∈ U.I, φ2 g = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hg)
  have hCb : ∀ G ∈ coefficientBounds B N hι, DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C G) - map PowerSeries.C G ∈ J := by
    intro G hG
    obtain ⟨Q, hQ⟩ := F.gen G hG
    have e1 : φ1 G = φ1 (aeval (R := residue U.K') F.y Q) := by rw [← sub_eq_zero, ← map_sub]; exact hI1 _ hQ
    have e2 : φ2 G = φ2 (aeval (R := residue U.K') F.y Q) := by rw [← sub_eq_zero, ← map_sub]; exact hI2 _ hQ
    have e3 : φ1 (aeval (R := residue U.K') F.y Q) = φ2 (aeval (R := residue U.K') F.y Q) := congrArg (fun f => f Q) hagree
    exact Ideal.Quotient.eq.1 (e1.trans (e3.trans e2.symm))
  obtain ⟨G₀, hG₀⟩ := exists_coeff_approx B
  have hq0 : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hmem : map (IsLocalRing.residue (stalk U.K')) (G₀ ^ p ^ N) ∈ coefficientBounds B N hι := by
    refine (mem_closure_iff B N hι _).2 ⟨(B.b : P) ^ p ^ N, pow_mem_coeffClosure B N B.b, ?_⟩
    rw [map_pow, SubmonoidClass.coe_pow, ← sub_pow_char_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hG₀ hq0.ne'
  have h2 := coeffNormalization_mem_of_mem_map U.I (p ^ N) (hCb _ hmem)
  rw [map_sub, coeffNormalization_mapC, if_neg hq0.ne', sub_zero, ← reduction_coeffSeq, mem_ideal_iff] at h2
  have h3 := evaluation_approx_dist B (G₀ ^ p ^ N) (p ^ N)
  have h4 : PowerSeries.coeff (p ^ N) (B.ψ (algebraEvaluation U (G₀ ^ p ^ N))) =
      (PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀))) ^ p ^ N := by
    rw [map_pow, map_pow, coeff_pow_self]
  have h5 : ‖PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀)) - 1‖ < 1 := by
    have hb1 : PowerSeries.coeff 1 (B.ψ B.b) = 1 := by rw [B.b_mov]; simp
    rw [← hb1]; exact lt_of_le_of_lt (norm_derivation_sub_le B 1 _ B.b) hG₀
  have h6 : ‖(PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀))) ^ p ^ N - 1‖ < 1 := by
    rw [show (1 : P) = 1 ^ p ^ N from (one_pow _).symm, ← sub_pow_char_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h5 hq0.ne'
  rw [h4] at h3
  have h7 : ‖(PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀))) ^ p ^ N‖ < 1 := by
    have e : (PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀))) ^ p ^ N =
        ((PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀))) ^ p ^ N -
          (algebraEvaluation U (coefficientNorm (p ^ N) (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C (G₀ ^ p ^ N)))) : P)) +
        (algebraEvaluation U (coefficientNorm (p ^ N) (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C (G₀ ^ p ^ N)))) : P) := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 h2)
  have h8 : ‖(1 : P)‖ < 1 := by
    have e : (1 : P) = (PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀))) ^ p ^ N -
        ((PowerSeries.coeff 1 (B.ψ (algebraEvaluation U G₀))) ^ p ^ N - 1) := by ring
    rw [e]; exact lt_of_le_of_lt (norm_sub_ne_of_reduction _ _) (max_lt h7 h6)
  rw [norm_one] at h8
  exact lt_irrefl _ h8

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
