import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.EvalLifts
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]

theorem norm_coeff_le_supNorm_aeval_of_isApproxRepresented {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffsNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u)) (hb1 : ∀ u, Desingularization.NonarchimedeanAnalysis.supNorm (b u) ≤ 1) {θ : ℝ} (hθ1 : θ < 1)
    (hmono : ∀ J, IsApproxRepresented τ b θ (monomial J (1 : F))) :
    ∀ (G : MvPolynomial (Fin m) F) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G) := by
  classical
  choose w hw using fun l => exists_mvPolynomial_eq_reduction_of_restricted (hτR l)
  choose g hg using fun u => exists_mvPolynomial_eq_reduction_of_restricted (hb u)
  have hbI : ∀ u, CoeffsNormLeOne (b u) := fun u I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted (hb u)) I).trans (hb1 u)
  set A := Algebra.adjoin (UnitBallResidueField F) (Set.range w) with hAdef
  have hA : ∀ D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, Desingularization.NonarchimedeanAnalysis.IsRestricted D → Desingularization.NonarchimedeanAnalysis.supNorm D ≤ 1 → ∃ q ∈ A,
      (q : MvPowerSeries (Fin m) (UnitBallResidueField F)) = reduction (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ D) := by
    intro D hD hD1
    obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_approx hD (by norm_num : (0 : ℝ) < 1 / 2)
    have hpI : ∀ I, ‖p.coeff I‖ ≤ 1 := fun I => by
      have := hp2 I; rw [MvPolynomial.coeff_coe] at this
      exact this.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted hD) I).trans hD1)
    obtain ⟨pO, hpO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hpI
    refine ⟨MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO), ?_, ?_⟩
    · rw [hAdef, Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (D - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) := isRestricted_sub hD (isRestricted_coe p)
      have hsplit : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ D = MvPolynomial.aeval τ p + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D - p) := by
        rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.comp_add hτ (isRestricted_coe p) hR]; congr 1; abel
      have hs : Desingularization.NonarchimedeanAnalysis.supNorm (D - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) ≤ 1 / 2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by norm_num) fun I => (hp1 I).le
      have hsm : ∀ J, ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D - p))‖ < 1 := fun J =>
        ((norm_coeff_comp_le_supNorm hτ (isBounded_of_isRestricted hR) J).trans hs).trans_lt (by norm_num)
      rw [hsplit, reduction_add (coeffsNormLeOne_aeval hτ hpI) (fun J => (hsm J).le), reduction_eq_zero_of_norm_coeff_lt_one hsm, add_zero,
        reduction_aeval hτ hw pO hpO]
  have hmon : ∀ J, (MvPolynomial.monomial J (1 : UnitBallResidueField F)) ∈ Submodule.span A (Set.range g) := by
    intro J
    obtain ⟨D, hD, he⟩ := hmono J
    choose q hqA hq using fun u => hA (D u) (hD u).1 (hD u).2
    have hcI : ∀ u, CoeffsNormLeOne (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u)) := fun u I =>
      (norm_coeff_comp_le_supNorm hτ (isBounded_of_isRestricted (hD u).1) I).trans (hD u).2
    set e := (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u with he_def
    have heR : Desingularization.NonarchimedeanAnalysis.IsRestricted e := isRestricted_sub (isRestricted_monomial J 1) (isRestricted_sum_comp_mul hτ hτR hb _ fun u => (hD u).1)
    have hel : ∀ I, ‖coeff I e‖ < 1 := fun I => ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted heR) I).trans he).trans_lt hθ1
    have hsI : CoeffsNormLeOne (∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u) :=
      coeffsNormLeOne_sum _ _ fun u _ => coeffsNormLeOne_mul (hcI u) (hbI u)
    have hsplit : (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u + e := by
      rw [he_def]; abel
    have hred : reduction (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ u, reduction (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u)) * reduction (b u) := by
      rw [hsplit, reduction_add hsI (fun I => (hel I).le), reduction_eq_zero_of_norm_coeff_lt_one hel, add_zero,
        reduction_sum _ _ fun u _ => coeffsNormLeOne_mul (hcI u) (hbI u)]
      exact Finset.sum_congr rfl fun u _ => reduction_mul (hcI u) (hbI u)
    have hpoly : MvPolynomial.monomial J (1 : UnitBallResidueField F) = ∑ u, q u * g u := by
      apply MvPolynomial.coe_injective
      rw [MvPolynomial.coe_monomial, ← reduction_monomial_one, hred,
        ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
      exact Finset.sum_congr rfl fun u _ => by
        rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, hq u, hg u]
    rw [hpoly]
    refine Submodule.sum_mem _ fun u _ => ?_
    have : q u * g u = (⟨q u, hqA u⟩ : A) • g u := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have htop : Submodule.span A (Set.range g) = ⊤ := by
    refine eq_top_iff.2 fun P _ => ?_
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : MvPolynomial.monomial I (P.coeff I) =
        (⟨algebraMap (UnitBallResidueField F) _ (P.coeff I), A.algebraMap_mem _⟩ : A) • MvPolynomial.monomial I (1 : UnitBallResidueField F) := by
      show _ = algebraMap (UnitBallResidueField F) _ (P.coeff I) * MvPolynomial.monomial I (1 : UnitBallResidueField F)
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (hmon I)
  have : Module.Finite A (MvPolynomial (Fin m) (UnitBallResidueField F)) :=
    ⟨⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩
  have : Algebra.IsIntegral A (MvPolynomial (Fin m) (UnitBallResidueField F)) := Algebra.IsIntegral.of_finite A _
  have : Algebra.IsAlgebraic A (MvPolynomial (Fin m) (UnitBallResidueField F)) := Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul (UnitBallResidueField F) (MvPolynomial (Fin m) (UnitBallResidueField F)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (MvPolynomial.C_injective _ _)
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (UnitBallResidueField F) w (by simp)
  have hind : AlgebraicIndependent (UnitBallResidueField F) w := hB.1
  intro G I
  by_cases hG : G = 0
  · subst hG; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
  obtain ⟨I0, hI0, hmax⟩ := G.support.exists_max_image (fun I => ‖G.coeff I‖)
    (Finset.nonempty_iff_ne_empty.2 (by simpa using hG))
  set a := G.coeff I0
  have ha : a ≠ 0 := MvPolynomial.mem_support_iff.1 hI0
  have hle : ∀ I, ‖G.coeff I‖ ≤ ‖a‖ := fun I => by
    by_cases hI : I ∈ G.support
    · exact hmax I hI
    · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  set G' := a⁻¹ • G with hG'
  have hG'c : ∀ I, ‖G'.coeff I‖ ≤ 1 := by
    intro I
    rw [hG', MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 ha), mul_one]
    exact hle I
  obtain ⟨GO, hGO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hG'c
  have hGO1 : GO.coeff I0 = 1 := by
    apply Subtype.ext
    have := congrArg (MvPolynomial.coeff I0) hGO
    rw [MvPolynomial.coeff_map] at this
    change ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype (GO.coeff I0)) = _
    rw [this, hG', MvPolynomial.coeff_smul, smul_eq_mul, inv_mul_cancel₀ ha]; rfl
  have hGne : MvPolynomial.map (residueHom F) GO ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff I0) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, hGO1, map_one] at this
    exact one_ne_zero this
  have hne : reduction (MvPolynomial.aeval τ G') ≠ 0 := by
    rw [reduction_aeval hτ hw GO hGO]
    intro h
    rw [MvPolynomial.coe_eq_zero_iff] at h
    exact hGne (hind (h.trans (map_zero _).symm))
  obtain ⟨J, hJ⟩ : ∃ J, coeff J (reduction (MvPolynomial.aeval τ G')) ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (MvPowerSeries.ext hc)
  have h1 : 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G') :=
    (norm_coeff_eq_one_of_coeff_reduction_ne_zero (coeffsNormLeOne_aeval hτ hG'c) hJ).symm.le.trans
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isRestricted (isRestricted_aeval hτR _)) J)
  have hsm : MvPolynomial.aeval τ G' = a⁻¹ • MvPolynomial.aeval τ G := map_smul _ _ _
  rw [hsm, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (isBounded_of_isRestricted (isRestricted_aeval hτR G)), norm_inv] at h1
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_mul] at this
  exact (hle I).trans this

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation
