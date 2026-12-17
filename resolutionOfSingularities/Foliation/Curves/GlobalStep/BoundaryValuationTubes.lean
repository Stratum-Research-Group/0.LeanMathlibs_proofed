import Foliation.Curves.GlobalStep.BoundaryValuationSpaceCompact

namespace Foliation.Curves.GlobalStep.FrameOfVariety
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx; rw [← FrameOfVariety.spanIn_spanIn_of_le h S]; exact Submodule.subset_span hx

omit [Desingularization.PerfectBaseField k] in
theorem pt_ext {w w' : SeminormPoint k K} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w; cases w'; cases hR; cases hv; rfl

omit [Desingularization.PerfectBaseField k] in
theorem isRpow_unique {w w₁ w₂ : SeminormPoint k K} {t : ℝ} (h1 : IsRpow w w₁ t) (h2 : IsRpow w w₂ t) : w₁ = w₂ :=
  pt_ext (h1.1.trans h2.1.symm) (funext fun x => (h1.2 x).trans (h2.2 x).symm)

theorem inorm_isRpow {w w' : SeminormPoint k K} {t : ℝ} (ht : 0 < t) (h : IsRpow w w' t) {V : Model k K} {J : IdealSheaf k K}
    (hV : IsNormalVariety V) (hJ : IsCoherentIdeal V J) : idealNorm V J w' = idealNorm V J w ^ t := by
  obtain ⟨w'', h'', -, hn⟩ := (ChartProperties.valuationPointAxioms k).pow w t ht
  rw [isRpow_unique h h'']; exact hn V J hV hJ

omit [Desingularization.PerfectBaseField k] in
theorem untopD_eq {ν : AddValuation K (WithTop ℤ)} {x : K} {a : ℤ} (ha : ν x = a) :
    WithTop.untopD (0 : ℤ) (ν x) = a := by rw [ha]; rfl

open Classical in

noncomputable def pointOfValuation (ν : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    SeminormPoint k K where
  R := ⊤
  v x := if x = 0 then 0 else Real.exp (-((WithTop.untopD (0 : ℤ) (ν x) : ℤ) : ℝ))
  junk x hx := absurd Algebra.mem_top hx
  nonneg x := by split_ifs <;> positivity
  one := by
    rw [if_neg one_ne_zero, untopD_eq (a := 0) (by rw [AddValuation.map_one]; rfl)]; simp
  mul x _ y _ := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hy
    have hxy : ν (x * y) = ((a + b : ℤ) : WithTop ℤ) := by rw [AddValuation.map_mul, ha, hb]; rfl
    rw [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, untopD_eq hxy, untopD_eq ha, untopD_eq hb,
      ← Real.exp_add]
    push_cast; ring_nf
  add x _ y _ := by
    by_cases hxy : x + y = 0
    · rw [if_pos hxy]; exact le_max_of_le_left (by split_ifs <;> positivity)
    by_cases hx : x = 0
    · subst hx; simp only [zero_add]; exact le_max_right _ _
    by_cases hy : y = 0
    · subst hy; simp only [add_zero]; exact le_max_left _ _
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hy
    obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν hxy
    have hm := AddValuation.map_add ν x y
    rw [ha, hb, hc] at hm
    have hm' : min a b ≤ c := by exact_mod_cast hm
    rw [if_neg hxy, if_neg hx, if_neg hy, untopD_eq ha, untopD_eq hb, untopD_eq hc]
    rcases le_total a b with h | h
    · rw [min_eq_left h] at hm'
      exact le_max_of_le_left (Real.exp_le_exp.2 (by push_cast; exact_mod_cast neg_le_neg hm'))
    · rw [min_eq_right h] at hm'
      exact le_max_of_le_right (Real.exp_le_exp.2 (by push_cast; exact_mod_cast neg_le_neg hm'))
  triv c := by
    by_cases hc : c = 0
    · simp [hc]
    rw [if_neg ((map_ne_zero _).2 hc), untopD_eq (a := 0) (by rw [hk c hc]; rfl)]; simp
  supp x _ := by
    unfold IsUnitIn
    by_cases hx : x = 0
    · simp [hx]
    rw [if_neg hx]
    simp only [Algebra.mem_top, true_and, ne_eq, hx, not_false_eq_true, not_true_eq_false, iff_false]
    exact (Real.exp_pos _).ne'

open Classical in
omit [Desingularization.PerfectBaseField k] in
theorem pointOfValuation_v_zero (ν : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    (pointOfValuation ν hk).v 0 = 0 := by
  show (if (0 : K) = 0 then 0 else _) = _; rw [if_pos rfl]

open Classical in
omit [Desingularization.PerfectBaseField k] in
theorem pointOfValuation_v (ν : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) {x : K}
    (hx : x ≠ 0) : (pointOfValuation ν hk).v x = Real.exp (-((WithTop.untopD (0 : ℤ) (ν x) : ℤ) : ℝ)) := by
  show (if x = 0 then 0 else _) = _; rw [if_neg hx]

omit [Desingularization.PerfectBaseField k] in
theorem pointOfValuation_centre {ν : AddValuation K (WithTop ℤ)} (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {R : Subalgebra k K} (hd : ValuationDominates ν (R : Set K)) : (pointOfValuation ν hk).HasCenter R := by
  refine ⟨le_top, fun f hf => ?_⟩
  obtain ⟨h0, hpos⟩ := hd f hf
  have hN : IsNonunitIn (R : Set K) f ↔ ¬ IsUnitIn R f := (isNonunitIn_iff_mem_nonUnits hf).trans ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨by rw [pointOfValuation_v_zero]; norm_num, fun _ hu => hu.2.1 rfl, fun _ => by rw [pointOfValuation_v_zero]; norm_num⟩
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hf0
  have hv : (pointOfValuation ν hk).v f = Real.exp (-(a : ℝ)) := by
    rw [pointOfValuation_v ν hk hf0, untopD_eq ha]
  rw [hv]
  rw [ha] at h0 hpos
  have h0' : (0 : ℤ) ≤ a := by exact_mod_cast h0
  have h0r : (0 : ℝ) ≤ a := by exact_mod_cast h0'
  refine ⟨Real.exp_le_one_iff.2 (by linarith), ?_⟩
  rw [← Real.exp_zero, Real.exp_lt_exp, ← hN, ← hpos]
  constructor
  · intro h; have : (0 : ℝ) < a := by linarith
    exact_mod_cast (show (0 : ℤ) < a by exact_mod_cast this)
  · intro h; have : (0 : ℤ) < a := by exact_mod_cast h
    have : (0 : ℝ) < a := by exact_mod_cast this
    linarith

section frame
variable {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β)
include hW hβ

theorem exists_isRpow_mem_analyticFrameSet_same_centre {w : SeminormPoint k K} (hR : w.R ∈ W) (h1 : (1 : K) ∈ β w.R) (hc : ∃ R ∈ W, w.HasCenter R)
    (hp : 0 < idealNorm W β w) (hl : idealNorm W β w < 1) :
    ∃ w' ∈ analyticFrameSet W β, ∃ t : ℝ, 0 < t ∧ IsRpow w w' t ∧ ∀ R, w'.HasCenter R ↔ w.HasCenter R := by
  have hlog : Real.log (idealNorm W β w) < 0 := Real.log_neg hp hl
  have ht : 0 < -1 / Real.log (idealNorm W β w) := div_pos_of_neg_of_neg (by norm_num) hlog
  obtain ⟨w', hpw, hcen, hn⟩ := (ChartProperties.valuationPointAxioms k).pow w _ ht
  refine ⟨w', ⟨⟨by rw [hpw.1]; exact hR, by rw [hpw.1]; exact h1, ?_⟩, ?_⟩, _, ht, hpw, hcen⟩
  · obtain ⟨R, hR', hcR⟩ := hc; exact ⟨R, hR', (hcen R).2 hcR⟩
  · rw [hn W β hW hβ, Real.rpow_def_of_pos hp]
    congr 1
    field_simp [hlog.ne]

theorem isRpow_mem_analyticFrameSet_unique {w w₁ w₂ : SeminormPoint k K} (hp : 0 < idealNorm W β w) (hl : idealNorm W β w < 1)
    (h1 : w₁ ∈ analyticFrameSet W β) (h2 : w₂ ∈ analyticFrameSet W β) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hp1 : IsRpow w w₁ t₁) (hp2 : IsRpow w w₂ t₂) : w₁ = w₂ := by
  have hlog : Real.log (idealNorm W β w) < 0 := Real.log_neg hp hl
  have e1 := inorm_isRpow ht₁ hp1 hW hβ
  have e2 := inorm_isRpow ht₂ hp2 hW hβ
  have he : idealNorm W β w ^ t₁ = idealNorm W β w ^ t₂ := by rw [← e1, ← e2, h1.2, h2.2]
  have := congrArg Real.log he
  rw [Real.log_rpow hp, Real.log_rpow hp] at this
  have ht : t₁ = t₂ := mul_right_cancel₀ hlog.ne this
  subst ht
  exact isRpow_unique hp1 hp2

theorem isClosed_tube {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') {V : Model k K}
    (hV : IsOpenSubspace V W') : IsClosed (tube W β V) := by
  have h := (normalizedTubePointsCompact k K 0 (GradedVarietyWithBoundary.ofVariety W hW β hβ)).2.2 W' V hW' hV
  have heq : tube W β V = (fun w : AnalyticFrameLocus W β => w.pt) ⁻¹' (GradedVarietyWithBoundary.ofVariety W hW β hβ).tube V := by
    ext w; constructor
    · rintro ⟨R, hR, hc⟩; exact ⟨w.2.1.1, w.2.1.2.1, R, hR, hc⟩
    · rintro ⟨-, -, R, hR, hc⟩; exact ⟨R, hR, hc⟩
  rw [heq]; exact h

theorem isOpen_tube {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') {I : IdealSheaf k K}
    (hI : IsCoherentIdeal W' I) : IsOpen (tube W β {R | R ∈ W' ∧ (1 : K) ∉ I R}) := by
  have hv := isVariety_of_isModel hW hβ hW'
  have hU : IsOpenSubspace {R ∈ W' | (1 : K) ∈ I R} W' := ((ChartProperties.idealSheafAxioms k).unit_open (isOpenIn_self hv) hI).1
  have hc := isClosed_tube hW hβ hW' hU
  have heq : tube W β {R | R ∈ W' ∧ (1 : K) ∉ I R} = (tube W β {R ∈ W' | (1 : K) ∈ I R})ᶜ := by
    ext w; constructor
    · rintro ⟨R, ⟨hR, hn⟩, hc⟩ ⟨R', ⟨hR', hu⟩, hc'⟩
      apply hn; rw [(ChartProperties.valuationPointAxioms k).cen_uniq hv hR hR' hc hc']; exact hu
    · intro hn
      obtain ⟨R, hR, hc⟩ := exists_centre_on_model hW hβ hW' w
      exact ⟨R, ⟨hR, fun hu => hn ⟨R, ⟨hR, hu⟩, hc⟩⟩, hc⟩
  rw [heq]; exact hc.isOpen_compl

theorem tube_preimageModel {W' W'' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W')
    (hW'' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W'') (hO : LiesOver W'' W') {S : Model k K} (hS : S ⊆ W') :
    tube W β (preimageModel W'' S) = tube W β S := by
  ext w; constructor
  · rintro ⟨R, ⟨hR, R0, hR0, hd⟩, hc⟩; exact ⟨R0, hR0, centre_of_dominates hc hd⟩
  · rintro ⟨R0, hR0, hc0⟩
    obtain ⟨R, hR, hc⟩ := exists_centre_on_model hW hβ hW'' w
    obtain ⟨R1, hR1, hd⟩ := hO R hR
    have := (ChartProperties.valuationPointAxioms k).cen_uniq (isVariety_of_isModel hW hβ hW') hR1 (hS hR0) (centre_of_dominates hc hd) hc0
    exact ⟨R, ⟨hR, R0, hR0, this ▸ hd⟩, hc⟩

theorem exists_isDivisorialPoint_centre {W' : Model k K} (hW' : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W') {R : Subalgebra k K}
    (hR : R ∈ W') (hB : (1 : K) ∉ pullback W β R) : ∃ w : AnalyticFrameLocus W β, w.pt.HasCenter R ∧ IsDivisorialPoint w.pt := by
  have hv := isVariety_of_isModel hW hβ hW'
  have hO : LiesOver W' W := ((modelProperties k).isVariety_and_modif_of_isModel hW').2.2.1.1

  have hne : R ≠ ⊤ := by
    intro hRt; apply hB
    obtain ⟨R0, hR0, hd⟩ := hO R hR
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hW) hβ hR0
    have hfβ : f ∈ β R0 := by rw [hT]; exact Submodule.subset_span hfT
    have hfp : f ∈ Submodule.span R {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ β R₀} :=
      Submodule.subset_span ⟨R0, hR0, hd, hfβ⟩
    have hfinv : f⁻¹ ∈ R := by rw [hRt]; exact Algebra.mem_top
    have h1 : (⟨f⁻¹, hfinv⟩ : R) • f = 1 := by show f⁻¹ * f = 1; exact inv_mul_cancel₀ hf0
    show (1 : K) ∈ Submodule.span R _
    rw [← h1]; exact Submodule.smul_mem _ _ hfp

  obtain ⟨hI, -⟩ := (ChartProperties.idealSheafAxioms k).closure hv hR hne
  have hIR : {f | f ∈ R ∧ (R ≤ R → f ∈ nonUnits R)} = nonUnits R := by
    ext f; exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
  obtain ⟨hW'', hmod, hpr, -⟩ := (ChartProperties.normalizedBlowupChartDescription k).var hv hI
  obtain ⟨R', hR', hd⟩ := (ChartProperties.normalizedBlowupProperties k).surj hv hmod (fun _ h => FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW'' h) hR
  have hlocR' := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW'' hR'
  obtain ⟨g, hg⟩ := hpr R' hR'
  rw [(ChartProperties.idealSheafAxioms k).pull_at hv hR hlocR' hd, hIR] at hg

  obtain ⟨-, -, hfrac, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hv hR)
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ R := by
    by_contra h; push_neg at h; exact hne (eq_top_iff.2 fun x _ => h x)
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hbN : b ∈ nonUnits R := ⟨hb, fun hu => hx (by rw [div_eq_mul_inv]; exact R.mul_mem ha hu.2.2)⟩
  have hgm : g ∈ spanIn R' (nonUnits R) := by rw [hg]; exact Submodule.subset_span rfl
  have hgN : g ∈ nonUnits R' := by
    rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hlocR']; exact Submodule.span_mono hd.2 hgm
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : b ∈ spanIn R' {(0 : K)} := by rw [← hg]; exact Submodule.subset_span hbN
    simp [spanIn] at this; exact hb0 this

  obtain ⟨ξ, hξ, hdvr, hgu⟩ := (ChartProperties.krullProperty k).ex (FrameOfVariety.isPoint_of_mem_isVariety hW'' hR') hgN hg0
  have hξW := ((ChartProperties.normalVarietyProperties k).gen hW'' hR').1 hξ
  have hgξ : g ∈ nonUnits ξ := ⟨hξW.2 hgN.1, hgu⟩
  obtain ⟨hlξ, -, hfrξ, -, hfr, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hW'' hξW.1)
  have hdom : Dominates ξ R := by
    refine ⟨le_trans hd.1 hξW.2, fun f hf => ?_⟩
    have h1 : f ∈ spanIn R' {g} := by rw [← hg]; exact Submodule.subset_span hf
    have h2 : f ∈ spanIn ξ {g} := spanIn_mono hξW.2 h1
    rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hlξ]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 hgξ) h2
  have := hdvr; have := hfr
  obtain ⟨ν, hν⟩ := exists_isNormalizedValuationOf_of_dvr_valuationRing ξ ((ChartProperties.krullProperty k).val hfrξ hdvr)
  have hPD : IsPrimeDivisorPoint _ ξ := ⟨hξW.1, IsDiscreteValuationRing.ringKrullDim_eq_one ξ⟩
  have hdiv : IsDivisorial k ν := isDivisorial_normalisedVal_of_isPrimeDivisorPoint hW'' hPD hν
  have hk := val_algebraMap_base_eq_zero_of_isNormalizedValuationOf hν
  have hc0 : (pointOfValuation ν hk).HasCenter R := pointOfValuation_centre hk (valuationDominates_of_dominates'' hν hdom)
  obtain ⟨R0, hR0, hd0⟩ := hO R hR
  have hc00 : (pointOfValuation ν hk).HasCenter R0 := centre_of_dominates hc0 hd0

  obtain ⟨-, hsurj⟩ := (modelProperties k).exists_tube_point_center hW' hR
  obtain ⟨w1, hw1, hw1t, -⟩ := hsurj hB
  have h1top : (1 : K) ∈ β ⊤ := hw1t ▸ hw1.1.2.1
  have hTop : (⊤ : Subalgebra k K) ∈ W := (ChartProperties.normalVarietyProperties k).top hW
  have hT : pointOfValuation ν hk ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).tube W := ⟨hTop, h1top, R0, hR0, hc00⟩
  have hpos : 0 < idealNorm W β (pointOfValuation ν hk) :=
    (modelProperties k).idealNorm_pos (isModel_ofVariety_self hW hβ) (isOpenIn_self hW) hβ ((isCosupportedIn_iff_pull hW hβ subset_rfl).1 (isCosupportedIn_self hW hβ)) hT
  have hlt : idealNorm W β (pointOfValuation ν hk) < 1 := by
    obtain ⟨-, -, -, -, -, hle, hiff⟩ := (ChartProperties.valuationPointAxioms k).norm_ops hW hβ hβ ⟨R0, hR0, hc00⟩
    refine lt_of_le_of_ne hle fun h => hB ?_
    exact Submodule.subset_span ⟨R0, hR0, hd0, (hiff R0 hR0 hc00).1 h⟩
  obtain ⟨w', hw', t, ht, hpw, hcen⟩ := exists_isRpow_mem_analyticFrameSet_same_centre hW hβ (w := pointOfValuation ν hk) hTop h1top ⟨R0, hR0, hc00⟩ hpos hlt
  refine ⟨⟨w', hw'⟩, (hcen R).2 hc0, ?_, ν, hdiv, t, ht, fun f hf => ?_⟩
  · show w'.R = ⊤; rw [hpw.1]; rfl
  · show w'.v f = _
    rw [hpw.2 f]
    rw [pointOfValuation_v ν hk hf, ← Real.exp_mul]; ring_nf

end frame

end

theorem tubeOpenClosedAndPreimage : TubeOpenClosedAndPreimage.{u} := by
  intro k K _ _ _ _ D X W β hX hF
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  refine ⟨fun W' hW' => ⟨fun I hI => isOpen_tube hW hβ (isModel_of_isFrameBlowupModel hW hβ hW') hI,
      fun V hV => isClosed_tube hW hβ (isModel_of_isFrameBlowupModel hW hβ hW') hV⟩,
    fun W' W'' hW' hW'' hO S hS => tube_preimageModel hW hβ (isModel_of_isFrameBlowupModel hW hβ hW') (isModel_of_isFrameBlowupModel hW hβ hW'') hO hS,
    fun w hR h1 hc hp hl => ⟨exists_isRpow_mem_analyticFrameSet_same_centre hW hβ hR h1 hc hp hl, ?_⟩,
    fun W' hW' R hR hB => exists_isDivisorialPoint_centre hW hβ (isModel_of_isFrameBlowupModel hW hβ hW') hR hB⟩
  rintro w₁ hw₁ w₂ hw₂ ⟨t₁, ht₁, hp1⟩ ⟨t₂, ht₂, hp2⟩
  exact isRpow_mem_analyticFrameSet_unique hW hβ hp hl hw₁ hw₂ ht₁ ht₂ hp1 hp2

end Foliation.Curves.GlobalStep.FrameOfVariety
