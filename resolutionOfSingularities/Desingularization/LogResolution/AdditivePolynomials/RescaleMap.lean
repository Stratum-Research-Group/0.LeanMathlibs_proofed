import Desingularization.LogResolution.AdditivePolynomials.DeckFiniteness
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

lemma map_rescale {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ} (i : P →+* Q) (lam : P)
    (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map i (rescale lam g) = rescale (i lam) (map i g) := by
  ext I
  rw [coeff_map, coeff_rescale, coeff_rescale, coeff_map, map_mul, map_pow]

theorem exists_map_eq_of_evalTsum_map_eq {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (hac : IsAlgClosed P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {j : ℕ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {z : Fin j → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    (hzβ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (β m)) = i (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β m))) : ∀ m, ∃ y : P, i y = z m := by
  classical
  letI alg : Algebra P Q := i.toAlgebra
  letI : NormedAlgebra P Q := { alg with
    norm_smul_le := fun r x => by
      rw [Algebra.smul_def, norm_mul]
      exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hi]) }
  have halg : algebraMap P Q = i := rfl
  set s : NNReal := Finset.univ.sup fun m => ‖z m‖₊ with hs
  have hs1 : (s : ℝ) < 1 := by
    have : s < 1 := (Finset.sup_lt_iff (by simp)).2 fun m _ => by
      have := hz m
      rw [← coe_nnnorm] at this
      exact_mod_cast this
    exact_mod_cast this
  have hzs : ∀ m, ‖z m‖ ≤ s := fun m => by
    rw [← coe_nnnorm]
    exact_mod_cast Finset.le_sup (f := fun m => ‖z m‖₊) (Finset.mem_univ m)
  set r : ℝ := max (s : ℝ) (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hs1 (by norm_num)
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlam
    linarith
  have hilam : ‖i lam‖ = r := by rw [hi, hlam]
  have hilam0 : i lam ≠ 0 := (map_ne_zero i).2 hlam0
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => rescale lam (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l))) with hf
  have hbd : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l))) := fun l =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβb l) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hrestr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (f l) := by
    intro l ε hε
    set M := Desingularization.NonarchimedeanAnalysis.supNorm (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l)))
    have hM := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l)))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_setOf_eq] at hI ⊢
    by_contra hdeg
    push_neg at hdeg
    have h1 : ‖coeff I (f l)‖ ≤ M * r ^ I.degree := by
      rw [hf, coeff_rescale, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbd l) I) (pow_nonneg hr0.le _)
    have h2 : M * r ^ I.degree ≤ (M + 1) * r ^ N :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr0.le hr1.le hdeg.le)
        (pow_nonneg hr0.le _) (by linarith)
    have h3 : (M + 1) * r ^ N < ε := by
      have := mul_lt_mul_of_pos_left hN (by linarith : (0:ℝ) < M + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (M + 1) ≠ 0)] at this
    linarith
  have hc : 0 < r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ :=
    mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hβQ : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β l)) := fun l => hasBoundedCoeffs_map i hi (hβb l)
  have hjac : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun l m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f l))))‖ := by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => i lam * a m := fun m => by
      rw [norm_mul, hilam]
      exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun l m => Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f l)))) =
        i lam • Matrix.of fun l m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i lam * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map i (β l))) := by
      ext l m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, halg, hf, formalPartialDeriv_rescale, formalPartialDeriv_sub_C,
        map_mul, map_C, map_rescale, evalTsum_C_mul, evalTsum_rescale, formalPartialDeriv_map]
    rw [e, Matrix.det_smul, det_formalPartialDeriv_eq_evalTsum_jacobian hβQ hy, norm_mul, norm_pow, hilam, Fintype.card_fin,
      jacobian_map, norm_evalTsum_of_hasConstantNorm (hasConstantNorm_map i hi hJ) hy, constantCoeff_map, hi]
  have hFZ2 := (hFZ P Q j f _ hc hrestr hjac).2
  set w : Fin j → Q := fun m => z m / i lam with hw
  have hzw : (fun m => i lam * w m) = z := funext fun m => by
    rw [hw]
    field_simp
  have hw1 : ∀ m, ‖w m‖ ≤ 1 := fun m => by
    rw [hw]
    simp only
    rw [norm_div, hilam, div_le_one hr0]
    exact (hzs m).trans (le_max_left _ _)
  have hw0 : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map (algebraMap P Q) (f l)) = 0 := fun l => by
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := hz
    rw [halg, hf]
    simp only
    rw [map_rescale, evalTsum_rescale, hzw, map_sub, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD (hβQ l) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hzβ l, sub_self]
  intro m
  have hsep := hFZ2 w hw1 hw0 m
  haveI := hac
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible P (minpoly.irreducible hsep.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one P (w m) hdeg
  refine ⟨lam * y, ?_⟩
  rw [map_mul, show i y = w m from hy, ← congr_fun hzw m]

end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
