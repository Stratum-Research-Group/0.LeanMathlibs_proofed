import Foliation.AllRanks.Global.FoliationFreePatching.SeparatingFunctionsAndCutValues
import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.StrongSeeing
import Foliation.Curves.GlobalStep.ColonIdeals
import Foliation.Curves.GlobalStep.StrongSeeingNeg

namespace Foliation.AllRanks.Global.FoliationFreePatching
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep Seeing GluingBlowupData

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem spanIn_singleton_of_isUnitIn {R : Subalgebra k K} {u : K} (hu : IsUnitIn R u) : spanIn R {u} = (R : Set K) := by
  ext x
  constructor
  · intro hx; exact Seeing.spanIn_subset_of_subset (Set.singleton_subset_iff.2 hu.1) hx
  · intro hx
    rw [mem_spanIn_singleton]
    exact ⟨x * u⁻¹, R.mul_mem hx hu.2.2, (inv_mul_cancel_right₀ hu.2.1 x).symm⟩

theorem pt_val_pow (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem isFrameSupported_neg {W : Model k K} {β : IdealSheaf k K} {P : IdealQuotientPresentation k K} (h : P.IsFrameSupported W β) : P.neg.IsFrameSupported W β :=
  ⟨h.2.1, h.1, h.2.2⟩

theorem neg_fn_apply {W : Model k K} {β : IdealSheaf k K} (P : IdealQuotientPresentation k K) (w : AnalyticFrameLocus W β) :
    P.neg.toFun W β w = - P.toFun W β w := by
  simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.neg]; ring

theorem exists_generators_of_principal_pull {W W' : Model k K} (hW : IsNormalVariety W) (hO : LiesOver W' W) {β : IdealSheaf k K} {P : IdealQuotientPresentation k K}
    (hP : P.IsFrameSupported W β) {R : Subalgebra k K} (hR : R ∈ W') (h1 : IsPrincipalAt (pullback W P.J₁) R)
    (h2 : IsPrincipalAt (pullback W P.J₂) R) :
    ∃ e₁ e₂ : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ pullback W P.J₁ R = spanIn R {e₁} ∧ pullback W P.J₂ R = spanIn R {e₂} := by
  obtain ⟨R₀, hR₀, hd⟩ := hO R hR
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  exact ⟨e₁, e₂, pull_generator_ne_zero hW hP.1.1 hR₀ hd he₁, pull_generator_ne_zero hW hP.2.1.1 hR₀ hd he₂, he₁, he₂⟩

theorem cutOffIdeal_eq_span_pow {W : Model k K} {P : IdealQuotientPresentation k K} (C : ℕ) {R : Subalgebra k K} {e₁ e₂ : K} (he₁0 : e₁ ≠ 0)
    (he₂0 : e₂ ≠ 0) (h1 : pullback W P.J₁ R = spanIn R {e₁}) (h2 : pullback W P.J₂ R = spanIn R {e₂}) :
    cutOffIdeal W P C R = spanIn R {(e₁ / e₂) ^ (C / P.N)} := by
  unfold cutOffIdeal
  apply Set.Subset.antisymm
  · unfold spanIn
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro x ⟨q, ⟨f₁, f₂, hf₁0, hf₂0, hf₁, hf₂, rfl⟩, rfl⟩
    have u1 : IsUnitIn R (f₁ / e₁) := isUnitIn_div_of_spanIn_eq he₁0 (hf₁.symm.trans h1)
    have u2 : IsUnitIn R (f₂ / e₂) := isUnitIn_div_of_spanIn_eq he₂0 (hf₂.symm.trans h2)
    have := (mem_spanIn_singleton (R := R) (x := (f₁ / f₂) ^ (C / P.N)) (g := (e₁ / e₂) ^ (C / P.N))).2
      ⟨((f₁ / e₁) * (f₂ / e₂)⁻¹) ^ (C / P.N), R.pow_mem (R.mul_mem u1.1 u2.2.2) _, by
        rw [← mul_pow]; congr 1; field_simp⟩
    exact this
  · unfold spanIn
    exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.singleton_subset_iff.2
      ⟨e₁ / e₂, ⟨e₁, e₂, he₁0, he₂0, h1, h2, rfl⟩, rfl⟩))

theorem div_mem_of_fn_nonneg {W W' : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hW' : IsNormalVariety W')
    (hO : LiesOver W' W) {P : IdealQuotientPresentation k K} (hP : P.IsFrameSupported W β) {R : Subalgebra k K} (hR : R ∈ W') {e₁ e₂ : K}
    (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (h1 : pullback W P.J₁ R = spanIn R {e₁}) (h2 : pullback W P.J₂ R = spanIn R {e₂})
    (h : ∀ w : AnalyticFrameLocus W β, w.pt.R = ⊤ → w.pt.HasCenter R → 0 ≤ P.toFun W β w) : e₁ / e₂ ∈ R := by
  obtain ⟨R₀, hR₀, hd⟩ := hO R hR
  have hRl := Seeing.isLocalSubalgebra_of_mem_isVariety hW' hR
  have hRpt := Seeing.isPoint_of_mem_isVariety hW' hR
  by_cases hB : (1 : K) ∈ pullback W β R
  · have hu := pull_generator_isUnitIn_of_one_mem_pull hW hβ hP.2.1.1 hP.2.1.2 hR₀ hRl hd hB h2
    rw [div_eq_mul_inv]; exact R.mul_mem (pull_generator_mem hW hP.1.1 hR₀ hRl hd h1) hu.2.2
  · refine ((ChartProperties.valuativeCriterion k).mem hRpt).2 fun w hwt hc => ?_
    obtain ⟨w', hw'L, t, ht, hpow, hc'⟩ := exists_isRpow_mem_analyticFrameSet_centre hW hβ hO hR hB hwt hc
    have hw't : w'.R = ⊤ := hpow.1.trans hwt
    have E := idealQuotientPresentation_fn_eq_log_generators hW hW' hO hP ⟨w', hw'L⟩ hR hc' h1 h2
    have h0 := h ⟨w', hw'L⟩ hw't hc'
    have hN : (0 : ℝ) < P.N := by exact_mod_cast hP.2.2
    have hv1 := pt_v_pos w hwt he₁0
    have hv2 := pt_v_pos w hwt he₂0
    change (P.N : ℝ) * P.toFun W β ⟨w', hw'L⟩ = - Real.log (w'.v e₁) + Real.log (w'.v e₂) at E
    rw [hpow.2, hpow.2, Real.log_rpow hv1, Real.log_rpow hv2] at E
    have h3 : t * (Real.log (w.v e₂) - Real.log (w.v e₁)) = (P.N : ℝ) * P.toFun W β ⟨w', hw'L⟩ := by
      rw [E]; ring
    have h4 : 0 ≤ t * (Real.log (w.v e₂) - Real.log (w.v e₁)) := by rw [h3]; exact mul_nonneg hN.le h0
    have h5 : Real.log (w.v e₁) ≤ Real.log (w.v e₂) := by
      have := (mul_nonneg_iff_of_pos_left ht).1 h4; linarith
    have h6 : w.v e₁ ≤ w.v e₂ := (Real.log_le_log_iff hv1 hv2).1 h5
    rw [pt_v_div w hwt _ he₂0]
    exact (div_le_one hv2).2 h6

theorem fn_nonneg_of_eff {W W' : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W)
    {β : IdealSheaf k K} {Q : IdealQuotientPresentation k K} (hQ : Q.IsFrameSupported W β) {R : Subalgebra k K} (hR : R ∈ W') {y : K}
    (hy : IsPresentationLocalEquation W Q R y) (hyR : y ∈ R) (w : AnalyticFrameLocus W β) (hwt : w.pt.R = ⊤) (hc : w.pt.HasCenter R) :
    0 ≤ Q.toFun W β w := by
  obtain ⟨f₁, f₂, hf₁0, hf₂0, h1, h2, rfl⟩ := hy
  have E := idealQuotientPresentation_fn_eq_log_generators hW hW' hO hQ w hR hc h1 h2
  have hv := (hc.2 _ hyR).1
  rw [pt_v_div w.pt hwt _ hf₂0] at hv
  have hv1 := pt_v_pos w.pt hwt hf₁0
  have hv2 := pt_v_pos w.pt hwt hf₂0
  have h5 : w.pt.v f₁ ≤ w.pt.v f₂ := (div_le_one hv2).1 hv
  have h6 := Real.log_le_log hv1 h5
  have hN : (0 : ℝ) < Q.N := by exact_mod_cast hQ.2.2
  have : 0 ≤ (Q.N : ℝ) * Q.toFun W β w := by rw [E]; linarith
  exact (mul_nonneg_iff_of_pos_left hN).1 this

theorem isCoherentIdeal_colon_of_isOpenIn {V W' : Model k K} (hV : IsOpenSubspace V W') {I₁ I₂ : IdealSheaf k K} (h1 : IsCoherentIdeal V I₁) (h2 : IsCoherentIdeal V I₂)
    (hpt : ∀ R ∈ V, ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ I₁ R = spanIn R {t} ∧ I₂ R = spanIn R {s} ∧ t / s ∈ R) :
    IsCoherentIdeal V (colonIdeal I₁ I₂) := by
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, hV.2⟩
  apply (ChartProperties.idealSheafAxioms k).loc
  intro R hR
  obtain ⟨t, s, ht, hs, hI1, hI2, hts⟩ := hpt R hR
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hV.2 R hR
  obtain ⟨S₁, hS₁f, -, -, hS₁⟩ := h1 A₀ hA₀ hA₀V
  have htR : t ∈ R := ((ChartProperties.idealSheafAxioms k).at_pt hVo h1 hR).1 (hI1 ▸ mem_spanIn_singleton_self R t)
  have hsR : s ∈ R := ((ChartProperties.idealSheafAxioms k).at_pt hVo h2 hR).1 (hI2 ▸ mem_spanIn_singleton_self R s)
  obtain ⟨f₁, -, -, hA₁, hRA₁, hA₁A₀, -, hg₁⟩ := exists_away_generator hA₀ hS₁f hS₁ hRA₀ htR hI1
  obtain ⟨S₂, hS₂f, -, -, hS₂⟩ := h2 _ hA₁ (hA₁A₀.trans hA₀V)
  obtain ⟨f₂, -, -, hA₂, hRA₂, hA₂A₁, -, hg₂⟩ := exists_away_generator hA₁ hS₂f hS₂ hRA₁ hsR hI2
  refine ⟨_, {t / s}, hA₂, hRA₂, ⟨?_, fun R' hR' => ?_⟩, t / s, rfl, div_ne_zero ht hs⟩
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, (ChartProperties.subalgebraSpectrumProperties k).mem_local]
    intro R' hR'
    have hR'V : R' ∈ V := hA₀V (hA₁A₀ (hA₂A₁ hR'))
    obtain ⟨t', s', ht', hs', hI1', hI2', hts'⟩ := hpt R' hR'V
    have u1 : IsUnitIn R' (t / t') := isUnitIn_div_of_spanIn_eq ht' (by rw [← hg₁ R' (hA₂A₁ hR'), hI1'])
    have u2 : IsUnitIn R' (s' / s) := isUnitIn_div_of_spanIn_eq hs (by rw [← hI2', hg₂ R' hR'])
    have : t / s = t' / s' * (t / t') * (s' / s) := by field_simp
    rw [this]
    exact R'.mul_mem (R'.mul_mem hts' u1.1) u2.1
  · exact colonIdeal_eq_spanIn_div hs (hg₁ R' (hA₂A₁ hR')) (hg₂ R' hR')

theorem cutOffIdeal_of_sees_of_fn_nonneg {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {J₀ : IdealSheaf k K}
    (hJ₀ : IsFrameSupportedIdeal W β J₀) {V : Model k K} (hV : IsOpenSubspace V (normalizedBlowup W J₀)) {P : IdealQuotientPresentation k K} (hs : SeesPresentation W β V P)
    (hpos : ∀ w : AnalyticFrameLocus W β, 0 ≤ P.toFun W β w) {C : ℕ} (hdiv : P.N ∣ C) :
    IsCoherentIdeal V (cutOffIdeal W P C) ∧ IsCosupportedIn V (cutOffIdeal W P C) (pullback W β) ∧
      (∀ R ∈ V, IsPrincipalAt (cutOffIdeal W P C) R ∧ cutOffIdeal W P C R ⊆ (R : Set K)) ∧
      (∀ w ∈ tube W β V, negLogIdealNorm V (cutOffIdeal W P C) w.pt = (C : ℝ) * P.toFun W β w) ∧
      ∀ R ∈ V, (∀ w : AnalyticFrameLocus W β, w.pt.R = ⊤ → w.pt.HasCenter R → P.toFun W β w ≤ 0) → cutOffIdeal W P C R = (R : Set K) := by
  have hW'v : IsNormalVariety (normalizedBlowup W J₀) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).1
  have hO : LiesOver (normalizedBlowup W J₀) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).2.1.1
  have hVO : LiesOver V W := fun R hR => hO R (hV.1 hR)
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, hV.2⟩
  have hP := hs.1
  have loc : ∀ R ∈ V, ∃ e₁ e₂ : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ pullback W P.J₁ R = spanIn R {e₁} ∧
      pullback W P.J₂ R = spanIn R {e₂} ∧ e₁ / e₂ ∈ R ∧ cutOffIdeal W P C R = spanIn R {(e₁ / e₂) ^ (C / P.N)} := by
    intro R hR
    obtain ⟨e₁, e₂, h10, h20, h1, h2⟩ := exists_generators_of_principal_pull hW hO hP (hV.1 hR) (hs.2 R hR).1 (hs.2 R hR).2
    exact ⟨e₁, e₂, h10, h20, h1, h2, div_mem_of_fn_nonneg hW hβ hW'v hO hP (hV.1 hR) h10 h20 h1 h2 (fun w _ _ => hpos w),
      cutOffIdeal_eq_span_pow C h10 h20 h1 h2⟩
  have hpowgen : ∀ R ∈ V, ∀ (J : IdealSheaf k K) (e : K), pullback W J R = spanIn R {e} →
      pullback W (powIdeal J (C / P.N)) R = spanIn R {e ^ (C / P.N)} := by
    intro R hR J e he
    obtain ⟨R₀, hR₀, hd⟩ := hVO R hR
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := J) (J := J) hW (Seeing.isLocalSubalgebra_of_mem_isVariety hW'v (hV.1 hR)) ⟨R₀, hR₀, hd⟩).2.2 (C / P.N)]
    exact IdealExtension.powIdeal_eq_spanIn_pow he (C / P.N)
  have hI1 : IsCoherentIdeal V (pullback W (powIdeal P.J₁ (C / P.N))) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hW hVo hVO (((ChartProperties.idealSheafAxioms k).ops hP.1.1 hP.1.1).2.2.1 (C / P.N))).1
  have hI2 : IsCoherentIdeal V (pullback W (powIdeal P.J₂ (C / P.N))) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hW hVo hVO (((ChartProperties.idealSheafAxioms k).ops hP.2.1.1 hP.2.1.1).2.2.1 (C / P.N))).1
  have hcolon : IsCoherentIdeal V (colonIdeal (pullback W (powIdeal P.J₁ (C / P.N))) (pullback W (powIdeal P.J₂ (C / P.N)))) := by
    refine isCoherentIdeal_colon_of_isOpenIn hV hI1 hI2 fun R hR => ?_
    obtain ⟨e₁, e₂, h10, h20, h1, h2, heff, -⟩ := loc R hR
    exact ⟨_, _, pow_ne_zero _ h10, pow_ne_zero _ h20, hpowgen R hR _ _ h1, hpowgen R hR _ _ h2,
      by rw [← div_pow]; exact R.pow_mem heff _⟩
  have hceq : ∀ R ∈ V, cutOffIdeal W P C R =
      colonIdeal (pullback W (powIdeal P.J₁ (C / P.N))) (pullback W (powIdeal P.J₂ (C / P.N))) R := by
    intro R hR
    obtain ⟨e₁, e₂, h10, h20, h1, h2, -, hcut⟩ := loc R hR
    rw [hcut, colonIdeal_eq_spanIn_div (pow_ne_zero _ h20) (hpowgen R hR _ _ h1) (hpowgen R hR _ _ h2), div_pow]
  refine ⟨fun A hA hAV => ?_, fun R hR f hf => ?_, fun R hR => ?_, fun w hw => ?_, fun R hR hneg => ?_⟩
  · obtain ⟨S, hSf, hSA, hne, hS⟩ := hcolon A hA hAV
    exact ⟨S, hSf, hSA, hne, fun R hR => (hceq R (hAV hR)).trans (hS R hR)⟩
  ·
    obtain ⟨e₁, e₂, h10, h20, h1, h2, heff, hcut⟩ := loc R hR
    have hcos1 : IsCosupportedIn V (pullback W P.J₁) (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW hVo hVO hP.1.1).2.1 β hP.1.2
    obtain ⟨hfR, n, hn⟩ := hcos1 R hR hf
    rw [h1, Seeing.spanIn_spanIn_of_le le_rfl, mem_spanIn_singleton] at hn
    obtain ⟨r, hr, hre⟩ := hn
    obtain ⟨R₀, hR₀, hd⟩ := hVO R hR
    have he₂R : e₂ ∈ R := pull_generator_mem hW hP.2.1.1 hR₀ (Seeing.isLocalSubalgebra_of_mem_isVariety hW'v (hV.1 hR)) hd h2
    refine ⟨hfR, n * (C / P.N), ?_⟩
    rw [hcut, Seeing.spanIn_spanIn_of_le le_rfl, mem_spanIn_singleton]
    refine ⟨(r * e₂) ^ (C / P.N), R.pow_mem (R.mul_mem hr he₂R) _, ?_⟩
    rw [pow_mul, hre, ← mul_pow]
    congr 1
    field_simp
  · obtain ⟨e₁, e₂, h10, h20, h1, h2, heff, hcut⟩ := loc R hR
    exact ⟨⟨_, hcut⟩, hcut ▸ Seeing.spanIn_subset_of_subset (Set.singleton_subset_iff.2 (R.pow_mem heff _))⟩
  ·
    obtain ⟨R, hR, hc⟩ := hw
    obtain ⟨e₁, e₂, h10, h20, h1, h2, heff, hcut⟩ := loc R hR
    have hg : (e₁ / e₂) ^ (C / P.N) ∈ R := R.pow_mem heff _
    have hn1 : idealNorm V (cutOffIdeal W P C) w.pt = idealNorm (normalizedBlowup W J₀) (cutOffIdeal W P C) w.pt :=
      (ChartProperties.valuationPointAxioms k).norm_res hW'v hV.1 ⟨R, hR, hc⟩
    have hn2 : idealNorm (normalizedBlowup W J₀) (cutOffIdeal W P C) w.pt = w.pt.v ((e₁ / e₂) ^ (C / P.N)) := by
      obtain ⟨⟨g, hgT, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := cutOffIdeal W P C) hW'v (hV.1 hR) hc
        (Set.finite_singleton _) (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 hg) hcut
      rw [Set.mem_singleton_iff.1 hgT] at hgv; exact hgv
    obtain ⟨hu1, hu2, hv1, hv2, hvq⟩ := localEquation_generators_isUnitIn_v_div hW hW'v hO hP w (hV.1 hR) hc h1 h2
    have hqR : e₁ / e₂ ∈ w.pt.R := by rw [div_eq_mul_inv]; exact w.pt.R.mul_mem hu1.1 hu2.2.2
    have E := idealQuotientPresentation_fn_eq_log_generators hW hW'v hO hP w (hV.1 hR) hc h1 h2
    have hCm : (C : ℝ) = ((C / P.N : ℕ) : ℝ) * P.N := by rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
    unfold negLogIdealNorm
    rw [hn1, hn2, pt_val_pow w.pt hqR, hvq, Real.log_pow, Real.log_div hv1.ne' hv2.ne', hCm]
    linear_combination (-(((C / P.N : ℕ) : ℝ))) * E
  ·
    obtain ⟨e₁, e₂, h10, h20, h1, h2, heff, hcut⟩ := loc R hR
    have hinv : e₂ / e₁ ∈ R := div_mem_of_fn_nonneg hW hβ hW'v hO (isFrameSupported_neg hP) (hV.1 hR) h20 h10 h2 h1
      (fun w hwt hc => by rw [neg_fn_apply]; linarith [hneg w hwt hc])
    have hu : IsUnitIn R (e₁ / e₂) := ⟨heff, div_ne_zero h10 h20, by rw [inv_div]; exact hinv⟩
    rw [hcut]
    exact spanIn_singleton_of_isUnitIn (GluingBlowupData.isUnitIn_pow hu _)

end

theorem cutOffIdealsExist' : CutOffIdealsExist.{u} := by
  intro k K _ _ _ _ W β hW hβ W' V hW' hV ψ q p p' hN hS hψ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨J₀, hJ₀, rfl⟩ := hW'
  have hW'v : IsNormalVariety (normalizedBlowup W J₀) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).1
  have hO : LiesOver (normalizedBlowup W J₀) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).2.1.1
  obtain ⟨⟨hp, hpR⟩, ⟨hp', hp'R⟩, hfn⟩ := hS
  have hNpos : (0 : ℝ) < p.N := by exact_mod_cast hp.2.2
  have k1 : ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W p.J₁ w.pt - negLogIdealNorm W p.J₂ w.pt = p.N * (ψ w - q) := by
    intro w
    have h : p.toFun W β w = ψ w - q := congrFun hψ w
    rw [← h]; simp only [IdealQuotientPresentation.toFun]; field_simp
  have k2 : ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W p'.J₁ w.pt - negLogIdealNorm W p'.J₂ w.pt = p.N * min (ψ w - q) 0 := by
    intro w
    have h : p'.toFun W β w = min (p.toFun W β w) 0 := congrFun hfn w
    rw [congrFun hψ w] at h
    rw [← h]; simp only [IdealQuotientPresentation.toFun]; rw [hN]; field_simp
  have A1 : ∀ w : AnalyticFrameLocus W β, (p.N : ℝ) * max 0 (ψ w - q) =
      negLogIdealNorm W (mulIdeal p.J₁ p'.J₂) w.pt - negLogIdealNorm W (mulIdeal p.J₂ p'.J₁) w.pt := by
    intro w
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp.1 hp'.2.1, FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp.2.1 hp'.1]
    have e1 := k1 w
    have e2 := k2 w
    have : max 0 (ψ w - q) = (ψ w - q) - min (ψ w - q) 0 := by
      rcases le_total (ψ w - q) 0 with h | h
      · rw [max_eq_left h, min_eq_left h]; ring
      · rw [max_eq_right h, min_eq_right h]; ring
    rw [this]
    linear_combination (-1 : ℝ) * e1 + e2
  have A2 : ∀ w : AnalyticFrameLocus W β, (p.N : ℝ) * max 0 ((q : ℝ) - ψ w) = negLogIdealNorm W p'.J₂ w.pt - negLogIdealNorm W p'.J₁ w.pt := by
    intro w
    have e2 := k2 w
    have : max 0 ((q : ℝ) - ψ w) = - min (ψ w - q) 0 := by
      rcases le_total (ψ w - q) 0 with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    rw [this]
    linear_combination e2

  have hPpB : (presPosPart p p').IsFrameSupported W β := ⟨FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp.1 hp'.2.1, FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp.2.1 hp'.1, hp.2.2⟩
  have hPpS : SeesPresentation W β V (presPosPart p p') :=
    ⟨hPpB, fun R hR => ⟨principal_pull_mulIdeal hW ⟨J₀, hJ₀, rfl⟩ hV hR (hpR R hR).1 (hp'R R hR).2,
      principal_pull_mulIdeal hW ⟨J₀, hJ₀, rfl⟩ hV hR (hpR R hR).2 (hp'R R hR).1⟩⟩
  have hPmS : SeesPresentation W β V p'.neg := ⟨isFrameSupported_neg hp', fun R hR => ⟨(hp'R R hR).2, (hp'R R hR).1⟩⟩
  have hPpfn : ∀ w : AnalyticFrameLocus W β, (presPosPart p p').toFun W β w = max 0 (ψ w - q) := by
    intro w
    show (negLogIdealNorm W (mulIdeal p.J₁ p'.J₂) w.pt - negLogIdealNorm W (mulIdeal p.J₂ p'.J₁) w.pt) / (p.N : ℝ) = _
    rw [← A1 w]; field_simp
  have hPmfn : ∀ w : AnalyticFrameLocus W β, p'.neg.toFun W β w = max 0 ((q : ℝ) - ψ w) := by
    intro w
    show (negLogIdealNorm W p'.J₂ w.pt - negLogIdealNorm W p'.J₁ w.pt) / (p'.N : ℝ) = _
    rw [hN, ← A2 w]; field_simp
  refine ⟨fun w => ⟨A1 w, A2 w⟩, fun C _hC hdiv => ?_⟩
  obtain ⟨i1, c1, pr1, v1, u1⟩ := cutOffIdeal_of_sees_of_fn_nonneg hW hβ hJ₀ hV hPpS (fun w => (hPpfn w).symm ▸ le_max_left _ _)
    (C := C) hdiv
  obtain ⟨i2, c2, pr2, v2, u2⟩ := cutOffIdeal_of_sees_of_fn_nonneg hW hβ hJ₀ hV hPmS (fun w => (hPmfn w).symm ▸ le_max_left _ _)
    (C := C) (show p'.N ∣ C by rw [hN]; exact hdiv)
  refine ⟨⟨i1, c1, pr1⟩, ⟨i2, c2, pr2⟩, fun w hw => ⟨?_, ?_⟩, fun R hR => u1 R hR.1 ?_, fun R hR => u2 R hR.1 ?_⟩
  · show negLogIdealNorm V (cutOffIdeal W (presPosPart p p') C) w.pt = _
    rw [v1 w hw, hPpfn w]
  · show negLogIdealNorm V (cutOffIdeal W p'.neg C) w.pt = _
    rw [v2 w hw, hPmfn w]
  · intro w hwt hc
    obtain ⟨y, hy, hyR⟩ := hR.2
    have h0 := fn_nonneg_of_eff hW hW'v hO (isFrameSupported_neg hp) (hV.1 hR.1) hy hyR w hwt hc
    rw [neg_fn_apply, congrFun hψ w] at h0
    rw [hPpfn w, max_eq_left (by linarith)]
  · intro w hwt hc
    obtain ⟨y, hy, hyR⟩ := hR.2
    have h0 := fn_nonneg_of_eff hW hW'v hO hp (hV.1 hR.1) hy hyR w hwt hc
    rw [congrFun hψ w] at h0
    rw [hPmfn w, max_eq_left (by linarith)]

end Foliation.AllRanks.Global.FoliationFreePatching
