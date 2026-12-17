import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiberSeries
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VariableExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SupportedPolynomials
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FiberCoefficientBounds
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.WeightedBlocks
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

noncomputable def point (a : Fin j → P) (x : valuationVector n j → P) : Fin n → P := fun m =>
  if h : (m : ℕ) < j then a ⟨m, h⟩ else x ⟨m, not_lt.1 h⟩

lemma point_castLE (hj : j ≤ n) (a : Fin j → P) (x : valuationVector n j → P) (m : Fin j) :
    point a x (Fin.castLE hj m) = a m := by
  simp [point, m.2]

lemma point_vertex (a : Fin j → P) (x : valuationVector n j → P) (m : valuationVector n j) : point a x m.1 = x m := by
  have : ¬ ((m.1 : ℕ) < j) := not_lt.2 m.2
  simp [point, this]

lemma monotone_mapDomain {σ τ : Type} (f : τ → P) (φ : σ → τ) (d : σ →₀ ℕ) :
    SeriesComposition.monomial f (Finsupp.mapDomain φ d) = SeriesComposition.monomial (f ∘ φ) d := by
  classical
  unfold SeriesComposition.monomial
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

lemma monotone_point (hj : j ≤ n) (a : Fin j → P) (x : valuationVector n j → P) (d : Fin j →₀ ℕ) (e : valuationVector n j →₀ ℕ) :
    SeriesComposition.monomial (point a x) (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val e) =
      SeriesComposition.monomial a d * SeriesComposition.monomial x e := by
  rw [SeriesComposition.monomial_add, monotone_mapDomain, monotone_mapDomain]
  congr 2
  · funext m; exact point_castLE hj a x m
  · funext m; exact point_vertex a x m

noncomputable def splitExtension (hj : j ≤ n) : (valuationVector n j →₀ ℕ) × (Fin j →₀ ℕ) ≃ (Fin n →₀ ℕ) where
  toFun q := Finsupp.mapDomain (Fin.castLE hj) q.2 + Finsupp.mapDomain Subtype.val q.1
  invFun K := (AnalyticFrame.DeckTransformationExistence.restrictValuation K, AnalyticFrame.DeckTransformationExistence.restrict hj K)
  left_inv q := by
    obtain ⟨e, d⟩ := q
    refine Prod.ext ?_ ?_
    · ext y
      simp only [AnalyticFrame.DeckTransformationExistence.restrictVector_apply, Finsupp.add_apply, AnalyticFrame.DeckTransformationExistence.mapBlock_variable,
        AnalyticFrame.DeckTransformationExistence.mapVector_variable, zero_add]
    · ext m
      simp only [AnalyticFrame.DeckTransformationExistence.restrict_apply, Finsupp.add_apply, AnalyticFrame.DeckTransformationExistence.mapBlock_castLE,
        AnalyticFrame.DeckTransformationExistence.mapVector_castLE, add_zero]
  right_inv K := AnalyticFrame.DeckTransformationExistence.split_eq hj K

variable [IsUltrametricDist P] [CompleteSpace P]

theorem evalAt_fiberAt (hj : j ≤ n) {a : Fin j → P} (ha : IsInDomain a) {x : valuationVector n j → P} (hx : ∀ m, ‖x m‖ < 1)
    {F : series n P} (hF : IsBounded F) : evalAt x (fiberAt hj a F) = evalAt (point a x) F := by
  have hpt : ∀ m, ‖point a x m‖ < 1 := fun m => by
    unfold point; split_ifs
    · exact ha _
    · exact hx _
  have hs := SeriesComposition.summable_eval hpt hF
  rw [SeriesComposition.eval_eq_tsum (point a x), ← (splitExtension hj).tsum_eq]
  have hs' := (splitExtension hj).summable_iff.2 hs
  rw [show (∑' c : (valuationVector n j →₀ ℕ) × (Fin j →₀ ℕ), coeff (splitExtension hj c) F * SeriesComposition.monomial (point a x) (splitExtension hj c))
      = ∑' c, ((fun I => coeff I F * SeriesComposition.monomial (point a x) I) ∘ (splitExtension hj)) c from rfl,
    Summable.tsum_prod hs']
  rw [SeriesComposition.eval_eq_tsum]
  apply tsum_congr; intro e
  simp only [Function.comp_apply, splitExtension, Equiv.coe_fn_mk]
  simp_rw [monotone_point hj a x, ← mul_assoc]
  rw [tsum_mul_right]
  congr 1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {σ : Type}
  [LinearOrder σ] [Finite σ]

lemma monotone_smul (c : P) (u : σ → P) (I : σ →₀ ℕ) :
    SeriesComposition.monomial (fun m => c * u m) I = c ^ I.degree * SeriesComposition.monomial u I := by
  classical
  simp only [SeriesComposition.monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

lemma exists_evalAt_gt (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))] {g : MvPowerSeries σ P} (hg : IsBounded g) {ε : ℝ}
    (hε : 0 < ε) : ∃ x : σ → P, (∀ m, ‖x m‖ < 1) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g - ε < ‖evalAt x g‖ := by
  classical
  by_cases hs : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g - ε < 0
  · exact ⟨0, fun m => by simp, hs.trans_le (norm_nonneg _)⟩
  push Not at hs
  set s := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g with hsdef
  have hs0 : 0 < s := by linarith
  obtain ⟨I0, hI0⟩ := SeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hg (c := s - ε / 2) (by linarith)
  have hne : g ≠ 0 := by
    rintro rfl; rw [map_zero, norm_zero] at hI0; linarith
  obtain ⟨r, hr0, hr1, hr⟩ := AnalyticFrame.DeckTransformationExistence.exists_radius_lt (a := s - ε) (c := ‖coeff I0 g‖) (by linarith)
    I0.degree
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  obtain ⟨I1, hw1, hmax, -⟩ := SeriesComposition.exists_max_weight hg hne hr0 hr1
  set M := SeriesComposition.weight r g I1 with hM
  have hM0 : s - ε < M := hr.trans_le (hmax I0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hw1 hs0) hr1
  have hsN : s * r ^ N < M := by
    have := mul_lt_mul_of_pos_left hN hs0; rwa [mul_div_cancel₀ _ hs0.ne'] at this
  have hwt : ∀ I, SeriesComposition.weight r g I ≤ s * r ^ I.degree := fun I =>
    mul_le_mul_of_nonneg_right (SeriesComposition.norm_coeff_le_supNorm hg I) (pow_nonneg hr0.le _)
  have hdeg : ∀ I : σ →₀ ℕ, N < I.degree → s * r ^ I.degree ≤ s * r ^ N := fun I hI =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hI.le) hs0.le
  obtain ⟨mu, hmu⟩ := honto M hw1.le
  have hmu0 : mu ≠ 0 := by rintro rfl; rw [norm_zero] at hmu; linarith
  let F : Finset (σ →₀ ℕ) := (SeriesComposition.finite_setOf_degree_le (σ := σ) N).toFinset
  have hF : ∀ I, I ∈ F ↔ I.degree ≤ N := fun I => by simp [F]
  let a : (σ →₀ ℕ) → P := fun I => coeff I g * lam ^ I.degree / mu
  let Q : MvPolynomial σ P := ∑ I ∈ F, MvPolynomial.monomial I (a I)
  have hQc : ∀ I, Q.coeff I = if I ∈ F then a I else 0 := fun I => by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hna : ∀ I, ‖a I‖ = SeriesComposition.weight r g I / M := fun I => by
    simp only [a, SeriesComposition.weight, norm_div, norm_mul, norm_pow, hlam, hmu]
  have hI1F : I1 ∈ F := by
    rw [hF]; by_contra h; push Not at h
    have := (hwt I1).trans (hdeg I1 h); linarith
  have hQ1 : ∀ I, ‖Q.coeff I‖ ≤ 1 := fun I => by
    rw [hQc]; split_ifs
    · rw [hna, div_le_one hw1]; exact hmax I
    · simp
  have hQI1 : ‖Q.coeff I1‖ = 1 := by rw [hQc, if_pos hI1F, hna, div_self hw1.ne']
  obtain ⟨u, hu1, hQu⟩ := SeriesComposition.exists_norm_evalAt_eq_one Q hQ1 hQI1
  set x : σ → P := fun m => lam * u m with hx
  have hxr : ∀ m, ‖x m‖ ≤ r := fun m => by
    rw [hx, norm_mul, hlam]; exact mul_le_of_le_one_right hr0.le (hu1 m)
  have hxD : ∀ m, ‖x m‖ < 1 := fun m => (hxr m).trans_lt hr1
  refine ⟨x, hxD, ?_⟩
  have hsum := SeriesComposition.summable_eval hxD hg
  rw [SeriesComposition.eval_eq_tsum, ← hsum.sum_add_tsum_compl (s := F)]
  have hfin : ∑ I ∈ F, coeff I g * SeriesComposition.monomial x I = mu * MvPolynomial.eval u Q := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro I _
    rw [hx, monotone_smul]; simp only [a, SeriesComposition.monomial]; field_simp
  have hA : ‖mu * MvPolynomial.eval u Q‖ = M := by rw [norm_mul, hmu, hQu, mul_one]
  have hB : ‖∑' I : ↑((F : Set (σ →₀ ℕ))ᶜ), coeff (I : σ →₀ ℕ) g * SeriesComposition.monomial x I‖ ≤ s * r ^ N := by
    apply SeriesComposition.norm_tsum_le_of_le (mul_nonneg hs0.le (pow_nonneg hr0.le _))
    intro I
    have hI : N < (I : σ →₀ ℕ).degree := by
      have := I.2; simp only [Set.mem_compl_iff, Finset.mem_coe, hF, not_le] at this; exact this
    refine (SeriesComposition.norm_term_le hr0.le hxr hg _).trans ((hdeg _ hI))
  rw [hfin, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hA]; linarith), hA]
  exact hM0.trans_le (le_max_left _ _)

lemma supNorm_le_of_points (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))] {τ : Type} [LinearOrder τ] [Finite τ]
    {A : MvPowerSeries σ P} {B : MvPowerSeries τ P} (hA : IsBounded A) (hB : IsBounded B)
    (h : ∀ x : σ → P, (∀ m, ‖x m‖ < 1) → ∃ x' : τ → P, (∀ m, ‖x' m‖ < 1) ∧
      ‖evalAt x A‖ ≤ ‖evalAt x' B‖) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm A ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨x, hx, hgt⟩ := exists_evalAt_gt honto hA hε
  obtain ⟨x', hx', hle⟩ := h x hx
  have := SeriesComposition.norm_eval_le (fun m => (hx' m).le) B hB
  linarith

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, IntegralityCondition (a s)) {f : MvPowerSeries σ P} (hf : IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst a f) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  apply SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg f)
  intro e
  obtain ⟨d, hd⟩ := UniversalSplitting.SeparableFiberModel.exists_coeff_subst_le ha0 ha f e
  exact hd.trans (SeriesComposition.norm_coeff_le_supNorm hf d)

end

section
variable {P : Type u} [NormedField P] {n : ℕ}

lemma dependsOnlyOn_comp {S : Set (Fin n)} {τ : Fin n → series n P} (hτ : ∀ m ∈ S, SupportedIn S (τ m)) {f : series n P}
    (hf : SupportedIn S f) : SupportedIn S (comparison τ f) := by
  classical
  intro J hJ m hm
  rw [SeriesComposition.coeff_comp] at hJ
  obtain ⟨I, hI⟩ : ∃ I, coeff I f * coeff J (SeriesComposition.monomialSet τ I) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hJ (by simp [hc])
  have hI1 : coeff I f ≠ 0 := left_ne_zero_of_mul hI
  have hI2 : coeff J (SeriesComposition.monomialSet τ I) ≠ 0 := right_ne_zero_of_mul hI
  have hmon : SupportedIn S (SeriesComposition.monomialSet τ I) := by
    unfold SeriesComposition.monomialSet Finsupp.prod
    apply AnalyticFrame.FiberCoefficients.prod_mem_supported
    intro i hi
    exact AnalyticFrame.FiberCoefficients.pow_mem_supported S (hτ i (hf I hI1 i hi)) _
  exact hmon J hI2 m hm

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.WeightedBlocks
