import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

namespace Foliation.Curves.GlobalStep.Seeing
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem localEquation_generators_isUnitIn_v_div {W W' : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W) {β : IdealSheaf k K}
    {p : IdealQuotientPresentation k K} (hp : p.IsFrameSupported W β) (w : AnalyticFrameLocus W β) {R : Subalgebra k K} (hR : R ∈ W') (hc : w.pt.HasCenter R)
    {e₁ e₂ : K} (h1 : pullback W p.J₁ R = spanIn R {e₁}) (h2 : pullback W p.J₂ R = spanIn R {e₂}) :
    IsUnitIn w.pt.R e₁ ∧ IsUnitIn w.pt.R e₂ ∧ 0 < w.pt.v e₁ ∧ 0 < w.pt.v e₂ ∧
      w.pt.v (e₁ / e₂) = w.pt.v e₁ / w.pt.v e₂ := by
  obtain ⟨R₀, hR₀, hd⟩ := hO R hR
  have hRl := Seeing.isLocalSubalgebra_of_mem_isVariety hW' hR
  have hu1 := generator_isUnitIn_of_le_one_mem hW hp.1.1 hp.1.2 w.2.1.1 w.2.1.2.1 hc.1 hR₀ hRl hd h1
  have hu2 := generator_isUnitIn_of_le_one_mem hW hp.2.1.1 hp.2.1.2 w.2.1.1 w.2.1.2.1 hc.1 hR₀ hRl hd h2
  have hv1 : w.pt.v e₁ ≠ 0 := fun h0 => ((w.pt.supp e₁ hu1.1).1 h0) hu1
  have hv2 : w.pt.v e₂ ≠ 0 := fun h0 => ((w.pt.supp e₂ hu2.1).1 h0) hu2
  have hmem : e₁ / e₂ ∈ w.pt.R := by rw [div_eq_mul_inv]; exact w.pt.R.mul_mem hu1.1 hu2.2.2
  have hm := w.pt.mul (e₁ / e₂) hmem e₂ hu2.1
  rw [div_mul_cancel₀ _ hu2.2.1] at hm
  exact ⟨hu1, hu2, lt_of_le_of_ne (w.pt.nonneg _) (Ne.symm hv1), lt_of_le_of_ne (w.pt.nonneg _) (Ne.symm hv2),
    eq_div_of_mul_eq hv2 hm.symm⟩

theorem seesPresentationStrongly_localEquation_mem_or_inv_mem {W W' V : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hW' : IsNormalVariety W')
    (hO : LiesOver W' W) (hVW' : V ⊆ W') {p p' : IdealQuotientPresentation k K} (hS : SeesPresentationStrongly W β V p p') {R : Subalgebra k K}
    (hR : R ∈ V) :
    (∃ q : K, IsPresentationLocalEquation W p R q ∧ q ∈ R) ∨ (∃ q : K, IsPresentationLocalEquation W p R q ∧ q⁻¹ ∈ R) := by
  obtain ⟨⟨hp, hpR⟩, ⟨hp', hp'R⟩, hfn⟩ := hS
  have hR' := hVW' hR
  obtain ⟨R₀, hR₀, hd⟩ := hO R hR'
  have hRl := Seeing.isLocalSubalgebra_of_mem_isVariety hW' hR'
  have hRpt := Seeing.isPoint_of_mem_isVariety hW' hR'
  have hRn : IsNormal R := ((ChartProperties.subalgebraSpectrumProperties k).pt hRpt).2.1
  obtain ⟨e₁, he₁⟩ := (hpR R hR).1
  obtain ⟨e₂, he₂⟩ := (hpR R hR).2
  have he₁0 := pull_generator_ne_zero hW hp.1.1 hR₀ hd he₁
  have he₂0 := pull_generator_ne_zero hW hp.2.1.1 hR₀ hd he₂
  have hq : IsPresentationLocalEquation W p R (e₁ / e₂) := ⟨e₁, e₂, he₁0, he₂0, he₁, he₂, rfl⟩
  by_cases hB : (1 : K) ∈ pullback W β R
  · left
    refine ⟨e₁ / e₂, hq, ?_⟩
    have hu := pull_generator_isUnitIn_of_one_mem_pull hW hβ hp.2.1.1 hp.2.1.2 hR₀ hRl hd hB he₂
    rw [div_eq_mul_inv]; exact R.mul_mem (pull_generator_mem hW hp.1.1 hR₀ hRl hd he₁) hu.2.2
  · obtain ⟨e₃, he₃⟩ := (hp'R R hR).1
    obtain ⟨e₄, he₄⟩ := (hp'R R hR).2
    have he₃0 := pull_generator_ne_zero hW hp'.1.1 hR₀ hd he₃
    have he₄0 := pull_generator_ne_zero hW hp'.2.1.1 hR₀ hd he₄
    have hN : (0 : ℝ) < p.N := by exact_mod_cast hp.2.2
    have hN' : (0 : ℝ) < p'.N := by exact_mod_cast hp'.2.2
    have ha0 : (e₁ / e₂) ^ p'.N ≠ 0 := pow_ne_zero _ (div_ne_zero he₁0 he₂0)
    have hb0 : (e₃ / e₄) ^ p.N ≠ 0 := pow_ne_zero _ (div_ne_zero he₃0 he₄0)
    have key : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R →
        w.v ((e₃ / e₄) ^ p.N) = max (w.v ((e₁ / e₂) ^ p'.N)) 1 := by
      intro w hwt hc
      obtain ⟨w', hw'L, t, ht, hpow, hc'⟩ := exists_isRpow_mem_analyticFrameSet_centre hW hβ hO hR' hB hwt hc
      have hf : p'.toFun W β ⟨w', hw'L⟩ = min (p.toFun W β ⟨w', hw'L⟩) 0 := congrFun hfn ⟨w', hw'L⟩
      have E1 : (p.N : ℝ) * p.toFun W β ⟨w', hw'L⟩ = - Real.log (w'.v e₁) + Real.log (w'.v e₂) :=
        idealQuotientPresentation_fn_eq_log_generators hW hW' hO hp ⟨w', hw'L⟩ hR' hc' he₁ he₂
      have E2 : (p'.N : ℝ) * p'.toFun W β ⟨w', hw'L⟩ = - Real.log (w'.v e₃) + Real.log (w'.v e₄) :=
        idealQuotientPresentation_fn_eq_log_generators hW hW' hO hp' ⟨w', hw'L⟩ hR' hc' he₃ he₄
      rw [hpow.2, hpow.2, Real.log_rpow (pt_v_pos w hwt he₁0), Real.log_rpow (pt_v_pos w hwt he₂0)] at E1
      rw [hpow.2, hpow.2, Real.log_rpow (pt_v_pos w hwt he₃0), Real.log_rpow (pt_v_pos w hwt he₄0)] at E2
      have hL : Real.log (w.v ((e₃ / e₄) ^ p.N)) = max (Real.log (w.v ((e₁ / e₂) ^ p'.N))) 0 := by
        rw [pt_v_pow w hwt, pt_v_div w hwt _ he₄0, Real.log_pow,
          Real.log_div (pt_v_pos w hwt he₃0).ne' (pt_v_pos w hwt he₄0).ne',
          pt_v_pow w hwt, pt_v_div w hwt _ he₂0, Real.log_pow,
          Real.log_div (pt_v_pos w hwt he₁0).ne' (pt_v_pos w hwt he₂0).ne']
        generalize p.toFun W β ⟨w', hw'L⟩ = f at E1 hf
        generalize p'.toFun W β ⟨w', hw'L⟩ = f' at E2 hf
        generalize Real.log (w.v e₁) = L1 at E1 ⊢
        generalize Real.log (w.v e₂) = L2 at E1 ⊢
        generalize Real.log (w.v e₃) = L3 at E2 ⊢
        generalize Real.log (w.v e₄) = L4 at E2 ⊢
        rcases le_total f 0 with h | h
        · rw [min_eq_left h] at hf
          rw [hf] at E2
          have h3 : t * ((p.N : ℝ) * (L3 - L4) - p'.N * (L1 - L2)) = 0 := by
            linear_combination (p.N : ℝ) * E2 - (p'.N : ℝ) * E1
          have h4 : (p.N : ℝ) * (L3 - L4) = p'.N * (L1 - L2) := by
            have := (mul_eq_zero.1 h3).resolve_left ht.ne'; linarith
          have h5 : (p.N : ℝ) * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le h
          have h6 : L2 - L1 ≤ 0 := by
            by_contra hc; push_neg at hc
            have := mul_pos ht hc; nlinarith
          rw [h4, max_eq_left (mul_nonneg hN'.le (by linarith))]
        · rw [min_eq_right h] at hf
          rw [hf, mul_zero] at E2
          have h5 : L3 - L4 = 0 := by
            have : t * (L3 - L4) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left ht.ne'
          have h6 : 0 ≤ (p.N : ℝ) * f := mul_nonneg hN.le h
          have h7 : 0 ≤ L2 - L1 := by
            by_contra hc; push_neg at hc
            have := mul_neg_of_pos_of_neg ht hc; nlinarith
          rw [h5, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hN'.le (by linarith))]
      calc w.v ((e₃ / e₄) ^ p.N) = Real.exp (Real.log (w.v ((e₃ / e₄) ^ p.N))) :=
            (Real.exp_log (pt_v_pos w hwt hb0)).symm
        _ = max (Real.exp (Real.log (w.v ((e₁ / e₂) ^ p'.N)))) (Real.exp 0) := by
            rw [hL]; exact Real.exp_monotone.map_max
        _ = _ := by rw [Real.exp_log (pt_v_pos w hwt ha0), Real.exp_zero]
    rcases mem_or_inv_mem_of_forall_pt hRpt ha0 hb0 key with h | h
    · left; exact ⟨_, hq, mem_of_pow_mem_of_normal hRn hp'.2.2 h⟩
    · right; refine ⟨_, hq, mem_of_pow_mem_of_normal hRn hp'.2.2 ?_⟩; rw [inv_pow]; exact h

end

theorem localEquationValueOfPresentation : LocalEquationValueOfPresentation.{u} := by
  intro k K _ _ _ _ D X W β hX hF W' V hW' hV p hp w _hw R hRV hc e₁ e₂ _he₁ _he₂ h1 h2
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  obtain ⟨hW'v, hMod⟩ := isFrameBlowupModel_isVariety_modif hWv hW'
  obtain ⟨hu1, hu2, -, -, hv⟩ := localEquation_generators_isUnitIn_v_div hWv hW'v hMod.1 hp.1 w (hV.1 hRV) hc h1 h2
  have hmem : e₁ / e₂ ∈ w.pt.R := by rw [div_eq_mul_inv]; exact w.pt.R.mul_mem hu1.1 hu2.2.2
  refine ⟨hmem, ⟨hmem, div_ne_zero hu1.2.1 hu2.2.1, ?_⟩, hv, idealQuotientPresentation_fn_eq_log_generators hWv hW'v hMod.1 hp.1 w (hV.1 hRV) hc h1 h2⟩
  rw [inv_div, div_eq_mul_inv]; exact w.pt.R.mul_mem hu2.1 hu1.2.2

theorem strongSeeingSplitsBySign : StrongSeeingSplitsBySign.{u} := by
  intro k K _ _ _ _ D X W β hX hF W' V hW' hV p p' hS
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ := hF.2.1
  obtain ⟨hW'v, hMod⟩ := isFrameBlowupModel_isVariety_modif hWv hW'
  have hi := fun R (hR : R ∈ V) => seesPresentationStrongly_localEquation_mem_or_inv_mem hWv hβ hW'v hMod.1 hV.1 hS hR
  have hN : (0 : ℝ) < p.N := by exact_mod_cast hS.1.1.2.2
  refine ⟨hi, ?_, ?_⟩
  · ext R; constructor
    · intro hR
      rcases hi R hR with ⟨q, hq, hqR⟩ | ⟨q, hq, hqR⟩
      · exact Or.inl ⟨hR, q, hq, hqR⟩
      · right
        refine ⟨hR, q⁻¹, ?_, hqR⟩
        obtain ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩ := hq
        exact ⟨e₂, e₁, h2, h1, he2, he1, by rw [inv_div]⟩
    · rintro (⟨hR, -⟩ | ⟨hR, -⟩) <;> exact hR
  · ext w; constructor
    · rintro ⟨R, ⟨hRV, q, hq, hqR⟩, hc⟩
      refine ⟨⟨R, hRV, hc⟩, ?_⟩
      obtain ⟨e₁, e₂, -, -, h1, h2, rfl⟩ := hq
      show 0 ≤ p.toFun W β w
      have E := idealQuotientPresentation_fn_eq_log_generators hWv hW'v hMod.1 hS.1.1 w (hV.1 hRV) hc h1 h2
      obtain ⟨-, -, hv1, hv2, hv⟩ := localEquation_generators_isUnitIn_v_div hWv hW'v hMod.1 hS.1.1 w (hV.1 hRV) hc h1 h2
      have hle : w.pt.v (e₁ / e₂) ≤ 1 := (hc.2 _ hqR).1
      rw [hv] at hle
      have hlog : Real.log (w.pt.v e₁ / w.pt.v e₂) ≤ 0 := Real.log_nonpos (div_pos hv1 hv2).le hle
      rw [Real.log_div hv1.ne' hv2.ne'] at hlog
      have : 0 ≤ (p.N : ℝ) * p.toFun W β w := by rw [E]; linarith
      by_contra hc'; push_neg at hc'
      have := mul_neg_of_pos_of_neg hN hc'; linarith
    · rintro ⟨⟨R, hRV, hc⟩, hf⟩
      have hf : 0 ≤ p.toFun W β w := hf
      rcases hi R hRV with ⟨q, hq, hqR⟩ | ⟨q, hq, hqR⟩
      · exact ⟨R, ⟨hRV, q, hq, hqR⟩, hc⟩
      · refine ⟨R, ⟨hRV, q, hq, ?_⟩, hc⟩
        obtain ⟨e₁, e₂, he10, he20, h1, h2, rfl⟩ := hq
        have E := idealQuotientPresentation_fn_eq_log_generators hWv hW'v hMod.1 hS.1.1 w (hV.1 hRV) hc h1 h2
        obtain ⟨hu1, hu2, hv1, hv2, hv⟩ := localEquation_generators_isUnitIn_v_div hWv hW'v hMod.1 hS.1.1 w (hV.1 hRV) hc h1 h2
        have hq1 : w.pt.v (e₁ / e₂) ≤ 1 := by
          rw [hv]
          have h0 : 0 ≤ (p.N : ℝ) * p.toFun W β w := mul_nonneg hN.le hf
          rw [E] at h0
          have : Real.log (w.pt.v e₁ / w.pt.v e₂) ≤ 0 := by rw [Real.log_div hv1.ne' hv2.ne']; linarith
          exact (Real.log_nonpos_iff (div_pos hv1 hv2).le).1 this
        have hmem : e₁ / e₂ ∈ w.pt.R := by rw [div_eq_mul_inv]; exact w.pt.R.mul_mem hu1.1 hu2.2.2
        have hmem' : (e₁ / e₂)⁻¹ ∈ w.pt.R := by
          rw [inv_div, div_eq_mul_inv]; exact w.pt.R.mul_mem hu2.1 hu1.2.2
        have hprod := w.pt.mul _ hmem _ hmem'
        rw [mul_inv_cancel₀ (div_ne_zero he10 he20), w.pt.one] at hprod
        have hinv_le : w.pt.v (e₁ / e₂)⁻¹ ≤ 1 := (hc.2 _ hqR).1
        have hinv : w.pt.v (e₁ / e₂)⁻¹ = 1 := by
          have h0 := w.pt.nonneg (e₁ / e₂)
          by_contra hne
          have hlt : w.pt.v (e₁ / e₂)⁻¹ < 1 := lt_of_le_of_ne hinv_le hne
          have h00 := w.pt.nonneg (e₁ / e₂)⁻¹
          nlinarith
        have hu : IsUnitIn R (e₁ / e₂)⁻¹ := by
          by_contra hn
          have := (hc.2 _ hqR).2.2 hn
          rw [hinv] at this; exact lt_irrefl _ this
        have := hu.2.2
        rwa [inv_inv] at this

theorem seesPassesToDominatingNormal : SeesPassesToDominatingNormal.{u} := by
  intro k K _ _ _ _ D X W β hX hF W' V hW' hV p hSee V' hV'pt hV'V
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ := hF.2.1
  obtain ⟨hW'v, hMod⟩ := isFrameBlowupModel_isVariety_modif hWv hW'
  have tr : ∀ R' R : Subalgebra k K, R ∈ V → Dominates R' R → IsLocalSubalgebra R' → ∀ (J : IdealSheaf k K) (e : K),
      pullback W J R = spanIn R {e} → pullback W J R' = spanIn R' {e} := by
    intro R' R hR hd hR'l J e he
    obtain ⟨R₀, hR₀, hd0⟩ := hMod.1 R (hV.1 hR)
    exact pull_principal_of_dominates hWv J hR₀ (Seeing.isLocalSubalgebra_of_mem_isVariety hW'v (hV.1 hR)) hR'l hd0 hd he
  have seesTr : ∀ q, SeesPresentation W β V q → SeesPresentation W β V' q := by
    rintro q ⟨hq, hqR⟩
    refine ⟨hq, fun R' hR' => ?_⟩
    obtain ⟨R, hR, hd⟩ := hV'V R' hR'
    have hl := isLocalSubalgebra_of_isPoint (hV'pt R' hR')
    obtain ⟨e₁, he₁⟩ := (hqR R hR).1
    obtain ⟨e₂, he₂⟩ := (hqR R hR).2
    exact ⟨⟨e₁, tr R' R hR hd hl _ _ he₁⟩, ⟨e₂, tr R' R hR hd hl _ _ he₂⟩⟩
  have locTr : ∀ R' R, R ∈ V → Dominates R' R → IsLocalSubalgebra R' → ∀ q, IsPresentationLocalEquation W p R q → IsPresentationLocalEquation W p R' q := by
    rintro R' R hR hd hl q ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩
    exact ⟨e₁, e₂, h1, h2, tr R' R hR hd hl _ _ he1, tr R' R hR hd hl _ _ he2, rfl⟩
  refine ⟨seesTr p hSee, ?_, fun p' hS => ⟨⟨seesTr p hS.1, seesTr p' hS.2.1, hS.2.2⟩, fun R' hR' => ?_⟩⟩
  · rintro R' ⟨hR', R, ⟨hRV, q, hq, hqR⟩, hd⟩
    exact ⟨hR', q, locTr R' R hRV hd (isLocalSubalgebra_of_isPoint (hV'pt R' hR')) q hq, hd.1 hqR⟩
  · obtain ⟨R, hR, hd⟩ := hV'V R' hR'
    have hl := isLocalSubalgebra_of_isPoint (hV'pt R' hR')
    rcases seesPresentationStrongly_localEquation_mem_or_inv_mem hWv hβ hW'v hMod.1 hV.1 hS hR with ⟨q, hq, hqR⟩ | ⟨q, hq, hqR⟩
    · exact Or.inl ⟨q, locTr R' R hR hd hl q hq, hd.1 hqR⟩
    · exact Or.inr ⟨q, locTr R' R hR hd hl q hq, hd.1 hqR⟩

end Foliation.Curves.GlobalStep.Seeing
