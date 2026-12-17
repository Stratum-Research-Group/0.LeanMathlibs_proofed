import Desingularization.LogResolution.AdditivePolynomials.FiberEvaluation
import Desingularization.LogResolution.AdditivePolynomials.FiberRestrictionOfBaseSeries
import Desingularization.LogResolution.AdditivePolynomials.VarsSubsetPBasis
import Desingularization.LogResolution.ContractionFlows.BoundedCoefficientSubstitution
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientComposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

noncomputable def appendPoint (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) : Fin n → P := fun m =>
  if h : (m : ℕ) < j then a ⟨m, h⟩ else x ⟨m, not_lt.1 h⟩

lemma appendPoint_castLE (hj : j ≤ n) (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (m : Fin j) :
    appendPoint a x (Fin.castLE hj m) = a m := by
  simp [appendPoint, m.2]

lemma appendPoint_val (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : appendPoint a x m.1 = x m := by
  have : ¬ ((m.1 : ℕ) < j) := not_lt.2 m.2
  simp [appendPoint, this]

lemma monomialEval_mapDomain {σ τ : Type} (f : τ → P) (φ : σ → τ) (d : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval f (Finsupp.mapDomain φ d) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (f ∘ φ) d := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

lemma monomialEval_appendPoint (hj : j ≤ n) (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (d : Fin j →₀ ℕ) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (appendPoint a x) (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val e) =
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a d * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x e := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, monomialEval_mapDomain, monomialEval_mapDomain]
  congr 2
  · funext m; exact appendPoint_castLE hj a x m
  · funext m; exact appendPoint_val a x m

noncomputable def exponentSplitEquiv (hj : j ≤ n) : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ) ≃ (Fin n →₀ ℕ) where
  toFun q := Finsupp.mapDomain (Fin.castLE hj) q.2 + Finsupp.mapDomain Subtype.val q.1
  invFun K := (AnalyticFrames.PointwiseOrthonormalFrame.restrictFiber K, AnalyticFrames.PointwiseOrthonormalFrame.restrictBase hj K)
  left_inv q := by
    obtain ⟨e, d⟩ := q
    refine Prod.ext ?_ ?_
    · ext y
      simp only [AnalyticFrames.PointwiseOrthonormalFrame.restrictFiber_apply, Finsupp.add_apply, AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_castLE_apply_frameIndex,
        AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_subtypeVal_apply_frameIndex, zero_add]
    · ext m
      simp only [AnalyticFrames.PointwiseOrthonormalFrame.restrictBase_apply, Finsupp.add_apply, AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_castLE_apply_castLE,
        AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_subtypeVal_apply_castLE, add_zero]
  right_inv K := AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_restrictBase_add_mapDomain_restrictFiber hj K

variable [IsUltrametricDist P] [CompleteSpace P]

theorem evalTsum_fiberAt (hj : j ≤ n) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P} (hx : ∀ m, ‖x m‖ < 1)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.evalTsum x (restrictToFiberAt hj a F) = Desingularization.NonarchimedeanAnalysis.evalTsum (appendPoint a x) F := by
  have hpt : ∀ m, ‖appendPoint a x m‖ < 1 := fun m => by
    unfold appendPoint; split_ifs
    · exact ha _
    · exact hx _
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hpt hF
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq (appendPoint a x), ← (exponentSplitEquiv hj).tsum_eq]
  have hs' := (exponentSplitEquiv hj).summable_iff.2 hs
  rw [show (∑' c : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ), coeff (exponentSplitEquiv hj c) F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (appendPoint a x) (exponentSplitEquiv hj c))
      = ∑' c, ((fun I => coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (appendPoint a x) I) ∘ (exponentSplitEquiv hj)) c from rfl,
    Summable.tsum_prod hs']
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  apply tsum_congr; intro e
  simp only [Function.comp_apply, exponentSplitEquiv, Equiv.coe_fn_mk]
  simp_rw [monomialEval_appendPoint hj a x, ← mul_assoc]
  rw [tsum_mul_right]
  congr 1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {σ : Type}
  [LinearOrder σ] [Finite σ]

lemma monomialEval_const_mul (c : P) (u : σ → P) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => c * u m) I = c ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

lemma exists_supNorm_sub_lt_norm_evalTsum (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] {g : MvPowerSeries σ P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) {ε : ℝ}
    (hε : 0 < ε) : ∃ x : σ → P, (∀ m, ‖x m‖ < 1) ∧ Desingularization.NonarchimedeanAnalysis.supNorm g - ε < ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g‖ := by
  classical
  by_cases hs : Desingularization.NonarchimedeanAnalysis.supNorm g - ε < 0
  · exact ⟨0, fun m => by simp, hs.trans_le (norm_nonneg _)⟩
  push Not at hs
  set s := Desingularization.NonarchimedeanAnalysis.supNorm g with hsdef
  have hs0 : 0 < s := by linarith
  obtain ⟨I0, hI0⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hg (c := s - ε / 2) (by linarith)
  have hne : g ≠ 0 := by
    rintro rfl; rw [map_zero, norm_zero] at hI0; linarith
  obtain ⟨r, hr0, hr1, hr⟩ := AnalyticFrames.PointwiseOrthonormalFrame.exists_pos_lt_one_lt_mul_pow (a := s - ε) (c := ‖coeff I0 g‖) (by linarith)
    I0.degree
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  obtain ⟨I1, hw1, hmax, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_max_weightedCoeffNorm hg hne hr0 hr1
  set M := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I1 with hM
  have hM0 : s - ε < M := hr.trans_le (hmax I0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hw1 hs0) hr1
  have hsN : s * r ^ N < M := by
    have := mul_lt_mul_of_pos_left hN hs0; rwa [mul_div_cancel₀ _ hs0.ne'] at this
  have hwt : ∀ I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I ≤ s * r ^ I.degree := fun I =>
    mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg I) (pow_nonneg hr0.le _)
  have hdeg : ∀ I : σ →₀ ℕ, N < I.degree → s * r ^ I.degree ≤ s * r ^ N := fun I hI =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hI.le) hs0.le
  obtain ⟨mu, hmu⟩ := honto M hw1.le
  have hmu0 : mu ≠ 0 := by rintro rfl; rw [norm_zero] at hmu; linarith
  let F : Finset (σ →₀ ℕ) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := σ) N).toFinset
  have hF : ∀ I, I ∈ F ↔ I.degree ≤ N := fun I => by simp [F]
  let a : (σ →₀ ℕ) → P := fun I => coeff I g * lam ^ I.degree / mu
  let Q : MvPolynomial σ P := ∑ I ∈ F, MvPolynomial.monomial I (a I)
  have hQc : ∀ I, Q.coeff I = if I ∈ F then a I else 0 := fun I => by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hna : ∀ I, ‖a I‖ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I / M := fun I => by
    simp only [a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm, norm_div, norm_mul, norm_pow, hlam, hmu]
  have hI1F : I1 ∈ F := by
    rw [hF]; by_contra h; push Not at h
    have := (hwt I1).trans (hdeg I1 h); linarith
  have hQ1 : ∀ I, ‖Q.coeff I‖ ≤ 1 := fun I => by
    rw [hQc]; split_ifs
    · rw [hna, div_le_one hw1]; exact hmax I
    · simp
  have hQI1 : ‖Q.coeff I1‖ = 1 := by rw [hQc, if_pos hI1F, hna, div_self hw1.ne']
  obtain ⟨u, hu1, hQu⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_norm_eval_eq_one Q hQ1 hQI1
  set x : σ → P := fun m => lam * u m with hx
  have hxr : ∀ m, ‖x m‖ ≤ r := fun m => by
    rw [hx, norm_mul, hlam]; exact mul_le_of_le_one_right hr0.le (hu1 m)
  have hxD : ∀ m, ‖x m‖ < 1 := fun m => (hxr m).trans_lt hr1
  refine ⟨x, hxD, ?_⟩
  have hsum := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hxD hg
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_compl (s := F)]
  have hfin : ∑ I ∈ F, coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I = mu * MvPolynomial.eval u Q := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro I _
    rw [hx, monomialEval_const_mul]; simp only [a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; field_simp
  have hA : ‖mu * MvPolynomial.eval u Q‖ = M := by rw [norm_mul, hmu, hQu, mul_one]
  have hB : ‖∑' I : ↑((F : Set (σ →₀ ℕ))ᶜ), coeff (I : σ →₀ ℕ) g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I‖ ≤ s * r ^ N := by
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hs0.le (pow_nonneg hr0.le _))
    intro I
    have hI : N < (I : σ →₀ ℕ).degree := by
      have := I.2; simp only [Set.mem_compl_iff, Finset.mem_coe, hF, not_le] at this; exact this
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_monomialEval_le hr0.le hxr hg _).trans ((hdeg _ hI))
  rw [hfin, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hA]; linarith), hA]
  exact hM0.trans_le (le_max_left _ _)

lemma supNorm_le_of_forall_exists_norm_evalTsum_le (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] {τ : Type} [LinearOrder τ] [Finite τ]
    {A : MvPowerSeries σ P} {B : MvPowerSeries τ P} (hA : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A) (hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B)
    (h : ∀ x : σ → P, (∀ m, ‖x m‖ < 1) → ∃ x' : τ → P, (∀ m, ‖x' m‖ < 1) ∧
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum x A‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum x' B‖) : Desingularization.NonarchimedeanAnalysis.supNorm A ≤ Desingularization.NonarchimedeanAnalysis.supNorm B := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨x, hx, hgt⟩ := exists_supNorm_sub_lt_norm_evalTsum honto hA hε
  obtain ⟨x', hx', hle⟩ := h x hx
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx' m).le) B hB
  linarith

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffNormLeOne (a s)) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  intro e
  obtain ⟨d, hd⟩ := ArtinSchreierFlows.FiberSystem.exists_norm_coeff_subst_le ha0 ha f e
  exact hd.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d)

end

section
variable {P : Type u} [NormedField P] {n : ℕ}

lemma varsSubset_comp {S : Set (Fin n)} {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hτ : ∀ m ∈ S, Desingularization.NonarchimedeanAnalysis.VarsSubset S (τ m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}
    (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  classical
  intro J hJ m hm
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp] at hJ
  obtain ⟨I, hI⟩ : ∃ I, coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hJ (by simp [hc])
  have hI1 : coeff I f ≠ 0 := left_ne_zero_of_mul hI
  have hI2 : coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) ≠ 0 := right_ne_zero_of_mul hI
  have hmon : Desingularization.NonarchimedeanAnalysis.VarsSubset S (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
    unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
    apply AnalyticFrames.RootComponentDecomposition.varsSubset_prod
    intro i hi
    exact AnalyticFrames.RootComponentDecomposition.varsSubset_pow S (hτ i (hf I hI1 i hi)) _
  exact hmon J hI2 m hm

end
end Desingularization.LogResolution.DeckTransformations.CoefficientComposition
