import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoeffBoundedLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def truncPoly (A : FormalFlow L) (f : L) (E : ℕ) : MvPolynomial (Fin 1) L :=
  ∑ i ∈ Finset.range E, MvPolynomial.monomial (Finsupp.single 0 i) (PowerSeries.coeff i (A.τ f))

theorem truncPoly_coeff (A : FormalFlow L) (f : L) {E e : ℕ} (he : e < E) :
    (truncPoly A f E).coeff (Finsupp.single 0 e) = PowerSeries.coeff e (A.τ f) := by
  classical
  unfold truncPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.mpr he) h

theorem eval₂_truncPoly (A : FormalFlow L) (f : L) (E : ℕ) (b : Fin 1 → Ω) :
    MvPolynomial.eval₂ (L.val : L →+* Ω) b (truncPoly A f E) = ∑ i ∈ Finset.range E, A.coeff i f * b 0 ^ i := by
  unfold truncPoly
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
  rfl

variable [CompleteSpace Ω]

theorem nnnorm_coeff_mul_pow_le_evalSeries_of_isGaussTuple (A : FormalFlow L) {t M r s : ℝ≥0} (hr : r < 1) {b : Fin 1 → Ω}
    (hG : IsGaussTuple (normValuation Ω) L.val b (fun _ => s)) (hb : ‖b 0‖₊ ≤ t * r) {f : L} (hf : CoeffBounded A t M f) (e : ℕ) :
    ‖A.coeff e f‖₊ * s ^ e ≤ ‖evalSeries A (b 0) f‖₊ := by
  have hs := hasSum_evalSeries A hf hb hr
  have ht := (continuous_nnnorm.tendsto _).comp hs.tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_gt_atTop e] with E hE
  have h := hG.2 (truncPoly A f E) (Finsupp.single 0 e)
  rw [truncPoly_coeff A f hE, eval₂_truncPoly] at h
  simpa [normValuation_apply, Fin.prod_univ_one, FormalFlow.coeff, seriesCoeff] using h

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem prod_nnnorm_boundaryCoord_le_logScale (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : ∏ j, ‖C.x j‖₊ ≤ ‖C.logScale i‖₊ := by
  have hle : ∀ j, ‖C.x j‖₊ ≤ 1 := fun j => (C.x_mem j).2.le
  rcases i with j | j
  · show _ ≤ ‖C.x j‖₊
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => hle i)
  · show _ ≤ ‖(1 : Ω)‖₊
    rw [nnnorm_one]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => hle i

theorem isContractiveOnDisc_of_isAffineModel (A : FormalFlow L) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hB : IsAffineModel (normValuation Ω) L B) {s : ℝ≥0}
    (h : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A s ‖(n : Ω)‖₊ n) : A.IsContractiveOnDisc s := by
  intro f e
  obtain ⟨g, hg, d, hd, hfe⟩ := (hB.2.2 f).1 f.2
  by_cases hd0 : d = 0
  · have : f = 0 := by ext; simp [hfe, hd0]
    subst this; simp [coeff_apply_zero]
  · have hgL := IsAffineModel.le_restrictScalars hB hg
    have hdL := IsAffineModel.le_restrictScalars hB hd
    refine coeffBounded_quotient_of_coeffBounded A (d := ⟨d, hdL⟩) (n := ⟨g, hgL⟩) ?_ hd0 (h _ hd) (h _ hg) e
    ext; simp [hfe, hd0]

variable [CompleteSpace Ω]

theorem radius_pos [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (A : FormalFlow L) (hBig : IsLargeExtension k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hF : IsFull (normValuation Ω) L)
    (hE : HasMonomialLocalUniformization (normValuation Ω) L) : 0 < A.radius := by
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hBig.ground
  obtain ⟨C0, hC0⟩ := hF
  obtain ⟨B, hB, -⟩ := A.Sg_aff
  obtain ⟨C2, hC2, -⟩ := hE B hB ∅ (by simp)
  obtain ⟨C, h0C, h2C⟩ := ((Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.localUniformizationOneRingDirected hw) L).2 hE C0 C2
  obtain ⟨J, -, -, -, hJ⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.logJacobianMonomialMultiplicative_of_isGround hw hDiv L hE C0 C h0C
  have heps : 0 < C.expNegEps := by
    rcases eq_or_ne C.expNegEps 0 with h | h
    · rw [h, mul_zero] at hJ; exact absurd hJ hC0.ne'
    · exact pos_iff_ne_zero.mpr h
  have hBR : B ≤ C.R := le_trans hC2.1 h2C.1.1
  obtain ⟨B'', hB'', hR⟩ := C.aff
  have hK : C.R ≤ L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    intro x hx
    have : x ∈ localizationAtCenter (normValuation Ω) B'' := by rw [← hR]; exact hx
    obtain ⟨g, hg, h, hh, -, rfl⟩ := this
    exact (IntermediateField.div_mem L (IsAffineModel.le_restrictScalars hB'' hg : g ∈ L) (IsAffineModel.le_restrictScalars hB'' hh : h ∈ L) : g / h ∈ L)
  obtain ⟨t, ht0, ht1, htB⟩ := exists_coeffBounded_of_mem_localizationAtCenter A hB''
  have hRB : ∀ f : C.R, CoeffBounded A t 1 ⟨f, hK f.2⟩ := fun f => htB _ (by rw [← hR]; exact f.2)
  set eps := C.expNegEps with heps_def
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
  have := IsAffineModel.essFiniteType hB
  obtain ⟨b, hb⟩ := hBig.gauss L (trdeg_lt_aleph0 k L) 1 (fun _ => t * r) (fun _ => htr)
  have hbn : ‖b 0‖₊ = t * r := hb.1 0
  let Q := evalAlgHom A C.R hK t r (b 0) hbn.le hr1 hRB
  have hQ : ∀ f : C.R, ‖Q f - (f : Ω)‖₊ ≤ r := fun f => by
    show ‖evalSeries A (b 0) ⟨f, hK f.2⟩ - (f : Ω)‖₊ ≤ r
    simpa using nnnorm_evalSeries_sub_le A (hRB f) hbn.le hr1
  have hNear : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IsNear (normValuation Ω) C ((L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).val.comp (Subalgebra.inclusion hK)) Q δ := by
    refine ⟨fun f => ?_, fun i f n hf hn => ?_⟩
    · show ‖Q f - (f : Ω)‖₊ < 1
      exact (hQ f).trans_lt hr1
    · show ‖Q f - (f : Ω)‖₊ ≤ δ * ‖(n : Ω)‖₊
      rw [hn]
      calc ‖Q f - (f : Ω)‖₊ ≤ δ * μ := (hQ f).trans hrδ
        _ ≤ δ * ‖C.logScale i‖₊ := by gcongr; exact prod_nnnorm_boundaryCoord_le_logScale C i
  obtain ⟨Q', hQ'1, hQ'2⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hw hDiv L hE C Ω (normValuation Ω) L.val
    ((L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).val.comp (Subalgebra.inclusion hK)) Q δ (fun f => rfl)
    (fun f g hfg => hfg) hNear hδ2
  have hfixB : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A (t * r) ‖(n : Ω)‖₊ n := by
    intro n hn
    have hnR : (n : Ω) ∈ C.R := hBR hn
    have hbd : CoeffBounded A t 1 n := by simpa using hRB ⟨n, hnR⟩
    have e1 : Q' n = evalSeries A (b 0) n := by
      have := hQ'1 ⟨n, hnR⟩ n rfl
      simpa [Q, evalAlgHom_apply] using this
    have h2 := hQ'2 n
    rw [e1] at h2
    change ‖evalSeries A (b 0) n - (n : Ω)‖₊ * eps ≤ δ * ‖(n : Ω)‖₊ at h2
    have h3 : ‖evalSeries A (b 0) n - (n : Ω)‖₊ ≤ ‖(n : Ω)‖₊ := by
      refine le_of_mul_le_mul_right (h2.trans ?_) heps
      rw [mul_comm]; gcongr
    have h4 : ‖evalSeries A (b 0) n‖₊ ≤ ‖(n : Ω)‖₊ := by
      have := IsUltrametricDist.nnnorm_add_le_max (evalSeries A (b 0) n - (n : Ω)) (n : Ω)
      rw [sub_add_cancel] at this
      exact this.trans (max_le h3 le_rfl)
    exact fun e => (nnnorm_coeff_mul_pow_le_evalSeries_of_isGaussTuple A hr1 hb hbn.le hbd e).trans h4
  have hfix : A.IsContractiveOnDisc (t * r) := isContractiveOnDisc_of_isAffineModel A hB hfixB
  have hle1 : t * r ≤ 1 := mul_le_one' ht1 hr1.le
  exact lt_min A.cap_pos (lt_of_lt_of_le htr (le_csSup (bddAbove_invariantRadiusSet A) ⟨hle1, hfix⟩))

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
