import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem mapsCoeffsInto_setOf_div_mem (hR : SemistableChartLogCoordinates vk) {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) {R₀ : Subalgebra vk.integer K} {b : K} (hbM : C.IsMonomial b)
    (hb0 : b ≠ 0) {σ : Type} (τ : PowerSeriesHom vk K σ) (hmv : IsDeformationMap τ) (hR₀ : MapsCoeffsInto τ (R₀ : Set K)) (hC : C.PreservesCoordinates τ) :
    MapsCoeffsInto τ {f | f ∈ R₀ ∧ f / b ∈ C.R} := by
  intro f hf d
  refine ⟨hR₀ f hf.1 d, ?_⟩
  obtain ⟨u, hu, -, hτb⟩ := (hR.mon C).2.2.2.2 τ hmv hC b hbM
  have h1 : τ f = MvPowerSeries.C b * (u * τ (f / b)) := by
    rw [← mul_assoc, ← hτb, ← map_mul, mul_div_cancel₀ _ hb0]
  rw [h1, MvPowerSeries.coeff_C_mul, mul_div_cancel_left₀ _ hb0]
  exact hasCoeffsIn_mul (S := C.R) hu (hC.1 _ hf.2) d

theorem exists_finite_span_eq_setOf_div_mem (hR : SemistableChartLogCoordinates vk) (hCF : ContractionFGOfConstantMem vk) {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) (hs : C.s = 0)
    {R₀ : Subalgebra vk.integer K} (h1 : IsPoint R₀) (hle : R₀ ≤ C.R) {b : K} (hbM : C.IsMonomial b) (hbC : b ∈ C.R) :
    ∃ T' : Set K, T'.Finite ∧ {f | f ∈ R₀ ∧ f / b ∈ C.R} = span R₀ T' := by
  have hb0 : b ≠ 0 := ((hR.mon C).2.2.2.1 b b hbM hbM).2.2
  have hq1 : algebraMap k K C.ϖ * ∏ j, C.x' j = algebraMap k K C.ϖ := by rw [prod_frameCoord_eq_one_of_numFrame_eq_zero C hs, mul_one]
  have hIeq : {f | f ∈ R₀ ∧ f ∈ span C.R {b}} = {f | f ∈ R₀ ∧ f / b ∈ C.R} := by
    ext f
    constructor
    · rintro ⟨hf, hfb⟩
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hfb
      exact ⟨hf, by rw [mul_div_cancel_right₀ _ hb0]; exact hr⟩
    · rintro ⟨hf, hfb⟩
      exact ⟨hf, mem_span_singleton_iff.2 ⟨f / b, hfb, (div_mul_cancel₀ _ hb0).symm⟩⟩
  have hconst : ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ span C.R {b} := by
    obtain ⟨M, hM⟩ := exists_pow_div_mem_of_isMonomial hR C hbM hbC (p := algebraMap k K C.ϖ * ∏ j, C.x' j)
      (by rw [hq1]; exact mem_radical_singleton_self (algebraMap_mem_of_valuation_le_one C.R C.ϖlt.le))
    rw [hq1] at hM
    refine ⟨C.ϖ ^ (M + 1), pow_ne_zero _ C.ϖne, ?_, mem_span_singleton_iff.2
      ⟨algebraMap k K C.ϖ * (algebraMap k K C.ϖ ^ M / b), C.R.mul_mem (algebraMap_mem_of_valuation_le_one C.R C.ϖlt.le) hM, ?_⟩⟩
    · rw [map_pow]; exact pow_lt_one₀ zero_le C.ϖlt (Nat.succ_ne_zero M)
    · rw [map_pow, pow_succ', mul_assoc, div_mul_cancel₀ _ hb0]
  obtain ⟨T', hT'fin, hT'⟩ := hCF h1 C.pt hle (algebraMap_mem_nonunitsIn_of_valuation_lt_one C) {b} (Set.finite_singleton b)
    (Set.singleton_subset_iff.2 hbC) hconst
  exact ⟨T', hT'fin, by rw [← hIeq, hT']⟩

theorem exists_point_in_normalizedBlowupChart_of_numFrame_eq_zero (hB : SpecLocalizationProperties vk) (hPt : ValuationPointProperties vk) (hG : GaussNormProperties vk) (hK : CoeffPreservationProperties vk) (hSA : CoeffSpanProperties vk) (hN : NormalizedBlowupProperties vk)
    (hR : SemistableChartLogCoordinates vk) (hCF : ContractionFGOfConstantMem vk) {η η₁ : SeminormPoint vk K} {R₀ : Subalgebra vk.integer K} {P : List (LocalPresentation vk K)} {φ : LocalPresentation vk K} (C : FramedSemistableRing η₁)
    {p : K} (h1 : IsPoint R₀) (h2 : η.HasCenter R₀) (h3 : IsUnitIn η.R p) (h5 : φ ∈ P)
    (h6 : ∀ q ∈ P, MapsCoeffsInto q.τ (R₀ : Set K) ∧ ScalesByUnit (R₀ : Set K) q.τ p ∧ C.PreservesCoordinates q.τ) (h7 : η₁.R = ⊤)
    (h8 : ∀ f ∈ R₀, η₁.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (φ.τ f)) (h9 : C.HasMonomialDenominators R₀) (h10 : p ∈ R₀)
    (h12 : p ∈ span C.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c}) (hs : C.s = 0) :
    ∃ (T : Set K) (j : K) (z : Subalgebra vk.integer K), T.Finite ∧ T ⊆ R₀ ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, p ^ n ∈ T) ∧
      (∀ q ∈ P, MapsCoeffsInto q.τ (span R₀ T)) ∧ z ∈ spec (normalizedBlowupChart R₀ T j) ∧ η.HasCenter z ∧ IsPoint z ∧
      (∀ q ∈ P, MapsCoeffsInto q.τ (z : Set K)) ∧ C.R ∈ spec z ∧ IsGenericTranslate φ.τ z C.R ∧ R₀ ≤ z ∧ z ≤ C.R ∧
      p ∈ radical z {j} ∧ (∀ f ∈ z, ∃ b ∈ R₀, b ∈ monomials (principalIdeal p) z ∧ f * b ∈ R₀) := by
  obtain ⟨A, G, b, hA, hCA, hGA, hbR, hbM, hGb⟩ := exists_isAffineChart_isMonomial_mul_generators_mem hB hR C h9
  have hb0 : b ≠ 0 := ((hR.mon C).2.2.2.1 b b hbM hbM).2.2
  have hbC : b ∈ C.R := h9.1 hbR
  have hq1 : algebraMap k K C.ϖ * ∏ j, C.x' j = algebraMap k K C.ϖ := by rw [prod_frameCoord_eq_one_of_numFrame_eq_zero C hs, mul_one]
  have hpq : p ∈ radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j} := by rw [hq1]; exact mem_radical_algebraMap_of_mem_span_valuation_lt_one C.ϖne h12
  obtain ⟨N, hpN⟩ := exists_pow_div_mem_of_isMonomial hR C hbM hbC hpq
  set I : Set K := {f | f ∈ R₀ ∧ f / b ∈ C.R} with hIdef
  have hspanI : span R₀ I = I := span_setOf_div_mem_eq h9.1 b
  have hIdealSubset : I ⊆ R₀ := fun f hf => hf.1
  obtain ⟨T', hT'fin, hT'⟩ := exists_finite_span_eq_setOf_div_mem hR hCF C hs h1 h9.1 hbM hbC
  obtain ⟨T₀, hT₀I, hT₀fin, hT₀span⟩ := hB.fin_span ⟨T', hT'fin, by rw [hspanI, ← hT']⟩ hIdealSubset
  set T : Set K := insert (p ^ N) T₀ with hTdef
  have hpNI : p ^ N ∈ I := ⟨R₀.pow_mem h10 N, hpN⟩
  have hTSubsetIdeal : T ⊆ I := Set.insert_subset hpNI hT₀I
  have hspanT : span R₀ T = I := by
    apply Set.Subset.antisymm
    · rw [← hspanI]; exact Submodule.span_mono hTSubsetIdeal
    · rw [← hspanI, ← hT₀span]; exact Submodule.span_mono (Set.subset_insert _ _)
  have hTfin : T.Finite := hT₀fin.insert _
  have hTR : T ⊆ R₀ := hTSubsetIdeal.trans hIdealSubset
  obtain ⟨j, hjT, hjmax⟩ := Set.exists_max_image T η.v hTfin ⟨_, Set.mem_insert _ _⟩
  have hvpN : 0 < η.v (p ^ N) := by rw [toFun_pow η h3.1]; exact pow_pos (toFun_pos_of_isUnitIn h3) N
  have hvj : 0 < η.v j := lt_of_lt_of_le hvpN (hjmax _ (Set.mem_insert _ _))
  have hjR : j ∈ R₀ := hTR hjT
  have hju : IsUnitIn η.R j := isUnitIn_of_toFun_ne_zero (h2.1 hjR) hvj.ne'
  have hj0 : j ≠ 0 := hju.2.1
  have hkeepT : ∀ q ∈ P, MapsCoeffsInto q.τ (span R₀ T) := fun q hq => by
    rw [hspanT]; exact mapsCoeffsInto_setOf_div_mem hR C hbM hb0 q.τ q.id0 (h6 q hq).1 (h6 q hq).2.2
  have hbI : b ∈ I := ⟨hbR, by rw [div_self hb0]; exact C.R.one_mem⟩
  obtain ⟨hjbu, -⟩ := isUnitIn_div_and_gaussNorm_eq hG h2 h7 C.cen h8 hTR hjT hjmax (hkeepT φ h5) (by rw [hspanT]; exact hbI) hb0
    (fun f hf => by rw [hspanT] at hf; exact hf.2)
  have hR₀n : IsNormal R₀ := (hB.pt h1).2.1
  obtain ⟨z, hzs, hcz⟩ := exists_mem_spec_normalizedBlowupChart_hasCenter hB hPt hR₀n h2 hTR hjR hju hjmax
  have hzpt : IsPoint z := isPoint_of_mem_spec_normalizedBlowupChart hB hN h1 hTfin hTR hzs
  have hzA : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A z := by
    obtain ⟨Cz, hCz, hzCz⟩ := hzpt
    exact ⟨Cz, hCz.1, hCz.2.1, (hB.spec_iff.1 hzCz).2⟩
  have hzn : IsNormal z := (hB.pt hzpt).2.1
  have hsz : IsLocalizationOf (normalizedBlowupChart R₀ T j) z := ((hB.spec_iff).1 hzs).2
  have hBz : adjoinQuotients R₀ T j ≤ z := (le_normalization _).trans hsz.1
  have hR₀z : R₀ ≤ z := (le_adjoinQuotients _ _ _).trans hBz
  have haway : ∀ g ∈ normalizedBlowupChart R₀ T j, ∃ m : ℕ, j ^ m * g ∈ R₀ := fun g hg =>
    (hB.mem_away hjR hj0).1 (normalizedBlowupChart_le_away hB hR₀n hTR hjR hj0 hg)
  have hkz : ∀ q ∈ P, MapsCoeffsInto q.τ (z : Set K) := fun q hq =>
    mapsCoeffsInto_of_isLocalizationOf hSA q.τ q.id0 hsz
      (hasCoeffsIn_of_mem_normalizedBlowupChart hSA hK q.τ hjT hj0 hjR (h6 q hq).1 (hkeepT q hq) q.id0 hzA hzn hBz haway)
  have hformz := toFun_eq_gaussNorm_expansion_of_mem hB hG h1 hR₀z hzpt hcz h7 (hkz φ h5) h8
  have hsC : normalizedBlowupChart R₀ T j ≤ C.R := normalizedBlowupChart_le_ring hB C h9.1 (fun t ht => (hTSubsetIdeal ht).2) hjbu hb0
  have hzC : z ≤ C.R := le_ring_of_toFun_eq_gaussNorm hG C hsz hsC hcz (hkz φ h5) hformz
  have hAC : A ≤ C.R := ((hB.spec_iff).1 hCA).2.1
  have hdivs : ∀ c ∈ I, c / j ∈ normalizedBlowupChart R₀ T j := fun c hc =>
    le_normalization _ (div_mem_adjoin_div_of_mem_span (T := T) j (by rw [hspanT]; exact hc))
  have hlocC : IsLocalizationOf (normalizedBlowupChart R₀ T j) C.R := by
    refine isLocalizationOf_ring_of_mul_generators_mem hB C hCA hGA (u := b / j) (fun g hg => ?_) (hdivs b hbI) ?_ hsC
    · rw [← mul_div_assoc]
      refine hdivs _ ⟨hGb g hg, ?_⟩
      rw [mul_div_cancel_right₀ _ hb0]
      exact hAC (by rw [← hGA]; exact Algebra.subset_adjoin (Finset.mem_coe.2 hg))
    · rw [← inv_div]; exact isUnitIn_inv hjbu
  have hCz := ring_mem_spec_of_isLocalizationOf hB C hsz.1 hzC hlocC
  have hgen : IsGenericTranslate φ.τ z C.R := hG.gen φ.τ hzpt φ.lev (hkz φ h5) hcz C.cen hCz hformz
  have hpj : p ∈ radical z {j} := by
    refine mem_radical_singleton_iff.2 ⟨hR₀z h10, N, p ^ N / j, hBz (div_mem_adjoinQuotients (Set.mem_insert _ _)), ?_⟩
    rw [div_mul_cancel₀ _ hj0]
  have hden := exists_monomial_mul_mem_of_isLocalizationOf_normalizedBlowupChart hB hR₀n hTR hjR hj0 hsz (hR₀z h10) hpj
  exact ⟨T, j, z, hTfin, hTR, hjT, hj0, ⟨N, Set.mem_insert _ _⟩, hkeepT, hzs, hcz, hzpt, hkz, hCz, hgen,
    hR₀z, hzC, hpj, hden⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
