import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CoefficientBoundsOnCenterLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def truncPolynomial (A : PowerSeriesFlow L) (f : L) (E : ℕ) : MvPolynomial (Fin 1) L :=
  ∑ i ∈ Finset.range E, MvPolynomial.monomial (Finsupp.single 0 i) (PowerSeries.coeff i (A.τ f))

theorem truncPolynomial_coeff (A : PowerSeriesFlow L) (f : L) {E e : ℕ} (he : e < E) :
    (truncPolynomial A f E).coeff (Finsupp.single 0 e) = PowerSeries.coeff e (A.τ f) := by
  classical
  unfold truncPolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_range.mpr he) h

theorem eval₂_truncPolynomial (A : PowerSeriesFlow L) (f : L) (E : ℕ) (b : Fin 1 → Ω) :
    MvPolynomial.eval₂ (L.val : L →+* Ω) b (truncPolynomial A f E) = ∑ i ∈ Finset.range E, A.coeff i f * b 0 ^ i := by
  unfold truncPolynomial
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
  rfl

variable [CompleteSpace Ω]

theorem nnnorm_coeff_mul_pow_le_nnnorm_evalSeries (A : PowerSeriesFlow L) {t M r s : ℝ≥0} (hr : r < 1) {b : Fin 1 → Ω}
    (hG : IsGaussPoint (normValuation Ω) L.val b (fun _ => s)) (hb : ‖b 0‖₊ ≤ t * r) {f : L} (hf : CoeffBounded A t M f) (e : ℕ) :
    ‖A.coeff e f‖₊ * s ^ e ≤ ‖evalSeries A (b 0) f‖₊ := by
  have hs := hasSum_evalSeries A hf hb hr
  have ht := (continuous_nnnorm.tendsto _).comp hs.tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_gt_atTop e] with E hE
  have h := hG.2 (truncPolynomial A f E) (Finsupp.single 0 e)
  rw [truncPolynomial_coeff A f hE, eval₂_truncPolynomial] at h
  simpa [normValuation_apply, Fin.prod_univ_one, PowerSeriesFlow.coeff, expansionCoeff] using h

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem prod_nnnorm_monomialCoords_le_logNormalizer (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : ∏ j, ‖C.x j‖₊ ≤ ‖C.logNormalizer i‖₊ := by
  have hle : ∀ j, ‖C.x j‖₊ ≤ 1 := fun j => (C.x_mem j).2.le
  rcases i with j | j
  · show _ ≤ ‖C.x j‖₊
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => hle i)
  · show _ ≤ ‖(1 : Ω)‖₊
    rw [nnnorm_one]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => hle i

theorem isNormNonincreasingOnDisc_of_isAffineModel (A : PowerSeriesFlow L) {κ : Subfield Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κ (normValuation Ω) L B) {s : ℝ≥0}
    (h : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A s ‖(n : Ω)‖₊ n) : A.IsNormNonincreasingOnDisc s := by
  intro f e
  obtain ⟨g, hg, d, hd, hfe⟩ := (hB.2.2 f).1 f.2
  by_cases hd0 : d = 0
  · have : f = 0 := by ext; simp [hfe, hd0]
    subst this
    simp [coeff_apply_zero]
  · have hgL := IsAffineModel.le_toSubalgebra hB hg
    have hdL := IsAffineModel.le_toSubalgebra hB hd
    refine coeffBounded_nnnorm_of_mul_eq A (d := ⟨d, hdL⟩) (n := ⟨g, hgL⟩) ?_ hd0 (h _ hd) (h _ hg) e
    ext
    simp [hfe, hd0]

variable [CompleteSpace Ω]

omit [CompleteSpace Ω] in
theorem expNegEpsBounds_and_existsFieldLiftNear [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) :
    ExpNegEpsBounds k Ω (normValuation Ω) ∧ ExistsFieldLiftNear k Ω (normValuation Ω) :=
  have h := logJacobian_and_point_properties_of_perfectField (k := k) (w := normValuation Ω) p (chartCoordsSpanPBasis_of_charP p hk) (monomialProperties_of_charP p hk) (existsUniqueDualDerivations_of_charP p hk) (localUniformizationIffMonomialCharts_of_charP p hk) (chartGroundedOfDenOverOrLE_of_charP p hk)
  ⟨h.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem isCompleteValuation_normValuation : Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation (normValuation Ω) := Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport.isCompleteValuation_nnnormValuation Ω

omit [CompleteSpace Ω] in
theorem norm_algebraMap_eq_one (A : PowerSeriesFlow L) (c : k) (hc : c ≠ 0) : ‖algebraMap k Ω c‖ = 1 := by
  have h1 : ‖algebraMap k Ω c‖₊ ≤ 1 := nnnorm_le_one_of_mem_axisRing A (A.Sg.algebraMap_mem c)
  have h2 : ‖algebraMap k Ω c⁻¹‖₊ ≤ 1 := nnnorm_le_one_of_mem_axisRing A (A.Sg.algebraMap_mem _)
  have h0 : 0 < ‖algebraMap k Ω c‖₊ := nnnorm_pos.2 (by simpa using hc)
  rw [map_inv₀, nnnorm_inv, inv_le_one₀ h0] at h2
  exact congrArg NNReal.toReal (le_antisymm h1 h2)

omit [CompleteSpace Ω] in
theorem mem_axisRing_of_mem_subfield (A : PowerSeriesFlow L) {κ : Subfield Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κ (normValuation Ω) L B)
    (hS : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B) : ∀ c ∈ κ, c ∈ A.Sg := fun c hc => by
  have : c ∈ centerLocalization (normValuation Ω) B := mem_centerLocalization_of_mem (hB.ground_subset c hc)
  rw [← hS] at this
  exact this

theorem radius_pos [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk0 : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (A : PowerSeriesFlow L) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ)
    (hGs : ∀ r : ℝ≥0, 0 < r → ∃ b : Fin 1 → Ω, IsGaussPoint (normValuation Ω) L.val b (fun _ => r)) (hF : IsThick (normValuation Ω) L)
    (hE : HasLocalMonomialization κ (normValuation Ω) L) : 0 < A.radius := by
  have hk := norm_algebraMap_eq_one A
  obtain ⟨B, hB, hBS⟩ := hA
  obtain ⟨C, hCG, hC2, -⟩ := hE B hB ∅ (by simp)
  have heps : 0 < C.infLogJacobianNorm := ((expNegEpsBounds_and_existsFieldLiftNear p hk0).1 κ L hE C hCG).2.2.1 hF
  have hBR : B ≤ C.R := hC2.1
  obtain ⟨B'', hB'', hR⟩ := id hCG
  have hK : C.R ≤ L.toSubalgebra := by
    intro x hx
    have : x ∈ centerLocalization (normValuation Ω) B'' := by rw [← hR]; exact hx
    obtain ⟨g, hg, h, hh, -, rfl⟩ := this
    exact (IntermediateField.div_mem L (IsAffineModel.le_toSubalgebra hB'' hg : g ∈ L) (IsAffineModel.le_toSubalgebra hB'' hh : h ∈ L) : g / h ∈ L)
  obtain ⟨t, ht0, ht1, htB⟩ := exists_coeffBounded_of_mem_centerLocalization A hk (mem_axisRing_of_mem_subfield A hB hBS) hB''
  have hRB : ∀ f : C.R, CoeffBounded A t 1 ⟨f, hK f.2⟩ := fun f => htB _ (by rw [← hR]; exact f.2)
  set eps := C.infLogJacobianNorm with heps_def
  set δ : ℝ≥0 := min (eps ^ 2) eps / 2 with hδ_def
  have hmin : 0 < min (eps ^ 2) eps := lt_min (pow_pos heps 2) heps
  have hδpos : 0 < δ := by rw [hδ_def]; exact div_pos hmin two_pos
  have hδ2 : δ < eps ^ 2 := (NNReal.half_lt_self hmin.ne').trans_le (min_le_left _ _)
  have hδ1 : δ ≤ eps := (NNReal.half_le_self _).trans (min_le_right _ _)
  set μ : ℝ≥0 := ∏ j, ‖C.x j‖₊ with hμ_def
  have hμ : 0 < μ := Finset.prod_pos fun j _ => nnnorm_pos.mpr (C.valIndep.1 j)
  set r : ℝ≥0 := min (δ * μ) (1 / 2) with hr_def
  have hr0 : 0 < r := lt_min (mul_pos hδpos hμ) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrδ : r ≤ δ * μ := min_le_left _ _
  have htr : 0 < t * r := mul_pos ht0 hr0
  obtain ⟨b, hb⟩ := hGs (t * r) htr
  have hbn : ‖b 0‖₊ = t * r := hb.1 0
  let Q := evalSeriesAlgHom A C.R hK t r (b 0) hbn.le hr1 hRB
  have hQ : ∀ f : C.R, ‖Q f - (f : Ω)‖₊ ≤ r := fun f => by
    show ‖evalSeries A (b 0) ⟨f, hK f.2⟩ - (f : Ω)‖₊ ≤ r
    simpa using nnnorm_evalSeries_sub_le A (hRB f) hbn.le hr1
  have hNear : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsNear (normValuation Ω) C ((L.val).comp (Subalgebra.inclusion hK)) Q δ := by
    refine ⟨⟨r, hr1, fun f => hQ f⟩, fun i f n hf hn => ?_⟩
    · show ‖Q f - (f : Ω)‖₊ ≤ δ * ‖(n : Ω)‖₊
      rw [hn]
      calc ‖Q f - (f : Ω)‖₊ ≤ δ * μ := (hQ f).trans hrδ
        _ ≤ δ * ‖C.logNormalizer i‖₊ := by gcongr; exact prod_nnnorm_monomialCoords_le_logNormalizer C i
  obtain ⟨Q', hQ'1, hQ'2⟩ := (expNegEpsBounds_and_existsFieldLiftNear p hk0).2 κ L hE C hCG hK Ω (normValuation Ω) isCompleteValuation_normValuation L.val Q δ (fun f => rfl) hNear hδ2
  have hfixB : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A (t * r) ‖(n : Ω)‖₊ n := by
    intro n hn
    have hnR : (n : Ω) ∈ C.R := hBR hn
    have hbd : CoeffBounded A t 1 n := by simpa using hRB ⟨n, hnR⟩
    have e1 : Q' n = evalSeries A (b 0) n := by
      have := hQ'1 ⟨n, hnR⟩
      simpa [Q, evalSeriesAlgHom_apply] using this
    have h2 := hQ'2 n
    rw [e1] at h2
    change ‖evalSeries A (b 0) n - (n : Ω)‖₊ * eps ≤ δ * ‖(n : Ω)‖₊ at h2
    have h3 : ‖evalSeries A (b 0) n - (n : Ω)‖₊ ≤ ‖(n : Ω)‖₊ := by
      refine le_of_mul_le_mul_right (h2.trans ?_) heps
      rw [mul_comm]
      gcongr
    have h4 : ‖evalSeries A (b 0) n‖₊ ≤ ‖(n : Ω)‖₊ := by
      have := IsUltrametricDist.nnnorm_add_le_max (evalSeries A (b 0) n - (n : Ω)) (n : Ω)
      rw [sub_add_cancel] at this
      exact this.trans (max_le h3 le_rfl)
    exact fun e => (nnnorm_coeff_mul_pow_le_nnnorm_evalSeries A hr1 hb hbn.le hbd e).trans h4
  have hfix : A.IsNormNonincreasingOnDisc (t * r) := isNormNonincreasingOnDisc_of_isAffineModel A hB hfixB
  have hle1 : t * r ≤ 1 := mul_le_one' ht1 hr1.le
  exact lt_min A.cap_pos (lt_of_lt_of_le htr (le_csSup (bddAbove_invariantRadii A) ⟨hle1, hfix⟩))

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
