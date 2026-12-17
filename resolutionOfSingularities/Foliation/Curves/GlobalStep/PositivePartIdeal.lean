import Foliation.Curves.GlobalStep.ColonIdeals
import Foliation.Curves.GlobalStep.BlowupSeesMinimum

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isCosupportedIn_colonIdeal {V : Model k K} (hV : IsNormalVariety V) {I₁ I₂ π : IdealSheaf k K} (h1 : IsCoherentIdeal V I₁) (h2 : IsCoherentIdeal V I₂)
    (hc : IsCosupportedIn V I₁ π) (hπ : ∀ R ∈ V, π R ⊆ R)
    (hpt : ∀ R ∈ V, ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ I₁ R = spanIn R {t} ∧ I₂ R = spanIn R {s} ∧ t / s ∈ R) :
    IsCosupportedIn V (colonIdeal I₁ I₂) π := by
  intro R hR x hx
  obtain ⟨t, s, -, hs0, e1, e2, -⟩ := hpt R hR
  have hsR : s ∈ R := isCoherentIdeal_subset hV h2 hR (e2 ▸ mem_spanIn_singleton_self R s)
  obtain ⟨-, n, hn⟩ := hc R hR hx
  refine ⟨hπ R hR hx, n, ?_⟩
  rw [colonIdeal_eq_spanIn_div hs0 e1 e2, Seeing.spanIn_spanIn_of_le le_rfl]
  rw [spanIn_isCoherentIdeal_eq hV h1 hR, e1, mem_spanIn_singleton] at hn
  obtain ⟨r, hr, hrx⟩ := hn
  rw [mem_spanIn_singleton]
  refine ⟨r * s, R.mul_mem hr hsR, ?_⟩
  rw [hrx]
  field_simp

end

def maxZeroIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] (W : Model k K) (p p' : IdealQuotientPresentation k K) (kk : ℕ) :
    IdealSheaf k K :=
  colonIdeal (powIdeal (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) kk) (powIdeal (mulIdeal (pullback W p.J₂) (pullback W p'.J₁)) kk)

theorem maxZeroIdeal_spec {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) {W' V : Model k K}
    (hB : IsFrameBlowupModel W β W') (hV : IsOpenSubspace V W') {p p' : IdealQuotientPresentation k K} (hs : SeesPresentationStrongly W β V p p')
    (hN : p'.N = p.N) (kk : ℕ) :
    IsCoherentIdeal V (maxZeroIdeal W p p' kk) ∧ (∀ R ∈ V, IsPrincipalAt (maxZeroIdeal W p p' kk) R) ∧
      IsCosupportedIn V (maxZeroIdeal W p p' kk) (pullback W β) ∧
      ∀ w ∈ tube W β V, negLogIdealNorm V (maxZeroIdeal W p p' kk) w.pt = kk * p.N * max 0 (p.toFun W β w) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hW'v, hW'm⟩ := isFrameBlowupModel_isVariety_modif hWv hB
  have hO' : LiesOver W' W := hW'm.1
  by_cases hne : V.Nonempty
  swap
  · have he : V = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    refine ⟨isCoherentIdeal_of_eq_empty he _, ?_, ?_, ?_⟩
    · intro R hR; rw [he] at hR; exact hR.elim
    · intro R hR; rw [he] at hR; exact hR.elim
    · rintro w ⟨R, hR, -⟩; rw [he] at hR; exact hR.elim
  have hVv : IsNormalVariety V := isVariety_of_isOpenIn hW'v hV hne
  have hOV : LiesOver V W := fun R hR => hO' R (hV.1 hR)
  obtain ⟨⟨hpB, hsee⟩, ⟨hp'B, hsee'⟩, hfn'⟩ := hs
  have hJ1 := hpB.1; have hJ2 := hpB.2.1; have hJ3 := hp'B.1; have hJ4 := hp'B.2.1
  have pull_I : ∀ {J : IdealSheaf k K}, IsFrameSupportedIdeal W β J → IsCoherentIdeal V (pullback W J) := fun hJ =>
    ((ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hVv) hOV hJ.1).1
  have pull_C : ∀ {J : IdealSheaf k K}, IsFrameSupportedIdeal W β J → IsCosupportedIn V (pullback W J) (pullback W β) := fun hJ =>
    ((ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hVv) hOV hJ.1).2.1 β hJ.2
  set P₁ := pullback W p.J₁; set P₂ := pullback W p.J₂; set P₃ := pullback W p'.J₁; set P₄ := pullback W p'.J₂
  have hI₁ : IsCoherentIdeal V (powIdeal (mulIdeal P₁ P₄) kk) := ((ChartProperties.idealSheafAxioms k).ops ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ1) (pull_I hJ4)).1
    ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ1) (pull_I hJ4)).1).2.2.1 kk
  have hI₂ : IsCoherentIdeal V (powIdeal (mulIdeal P₂ P₃) kk) := ((ChartProperties.idealSheafAxioms k).ops ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ2) (pull_I hJ3)).1
    ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ2) (pull_I hJ3)).1).2.2.1 kk

  have gens : ∀ R ∈ V, ∃ RW ∈ W, Dominates R RW ∧ ∃ e₁ e₂ e₃ e₄ : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧ e₄ ≠ 0 ∧
      e₁ ∈ R ∧ e₂ ∈ R ∧ e₃ ∈ R ∧ e₄ ∈ R ∧ P₁ R = spanIn R {e₁} ∧ P₂ R = spanIn R {e₂} ∧
      P₃ R = spanIn R {e₃} ∧ P₄ R = spanIn R {e₄} := by
    intro R hR
    obtain ⟨RW, hRW, hd⟩ := hOV R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hVv hR
    obtain ⟨e₁, h1⟩ := (hsee R hR).1
    obtain ⟨e₂, h2⟩ := (hsee R hR).2
    obtain ⟨e₃, h3⟩ := (hsee' R hR).1
    obtain ⟨e₄, h4⟩ := (hsee' R hR).2
    exact ⟨RW, hRW, hd, e₁, e₂, e₃, e₄, pull_generator_ne_zero hWv hJ1.1 hRW hd h1, pull_generator_ne_zero hWv hJ2.1 hRW hd h2,
      pull_generator_ne_zero hWv hJ3.1 hRW hd h3, pull_generator_ne_zero hWv hJ4.1 hRW hd h4, pull_generator_mem hWv hJ1.1 hRW hRl hd h1,
      pull_generator_mem hWv hJ2.1 hRW hRl hd h2, pull_generator_mem hWv hJ3.1 hRW hRl hd h3, pull_generator_mem hWv hJ4.1 hRW hRl hd h4,
      h1, h2, h3, h4⟩
  have hpt : ∀ R ∈ V, ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ powIdeal (mulIdeal P₁ P₄) kk R = spanIn R {t} ∧
      powIdeal (mulIdeal P₂ P₃) kk R = spanIn R {s} ∧ t / s ∈ R := by
    intro R hR
    obtain ⟨RW, hRW, hd, e₁, e₂, e₃, e₄, n1, n2, n3, n4, m1, m2, m3, m4, h1, h2, h3, h4⟩ := gens R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hVv hR
    have hRpt : IsPoint R := Seeing.isPoint_of_mem_isVariety hVv hR
    refine ⟨(e₁ * e₄) ^ kk, (e₂ * e₃) ^ kk, pow_ne_zero _ (mul_ne_zero n1 n4), pow_ne_zero _ (mul_ne_zero n2 n3),
      IdealExtension.powIdeal_eq_spanIn_pow (mulIdeal_eq_spanIn_mul_of_principal h1 h4) kk, IdealExtension.powIdeal_eq_spanIn_pow (mulIdeal_eq_spanIn_mul_of_principal h2 h3) kk, ?_⟩
    rw [(ChartProperties.valuativeCriterion k).mem hRpt]
    intro w hwt hwc
    by_cases h1B : (1 : K) ∈ pullback W β R
    · have u1 := pull_generator_isUnitIn_of_one_mem_pull hWv hβ hJ1.1 hJ1.2 hRW hRl hd h1B h1
      have u2 := pull_generator_isUnitIn_of_one_mem_pull hWv hβ hJ2.1 hJ2.2 hRW hRl hd h1B h2
      have u3 := pull_generator_isUnitIn_of_one_mem_pull hWv hβ hJ3.1 hJ3.2 hRW hRl hd h1B h3
      have u4 := pull_generator_isUnitIn_of_one_mem_pull hWv hβ hJ4.1 hJ4.2 hRW hRl hd h1B h4
      have hu : IsUnitIn R ((e₁ * e₄) ^ kk / (e₂ * e₃) ^ kk) := by
        rw [div_eq_mul_inv]
        exact isUnitIn_mul (GluingBlowupData.isUnitIn_pow (isUnitIn_mul u1 u4) kk) (isUnitIn_inv (GluingBlowupData.isUnitIn_pow (isUnitIn_mul u2 u3) kk))
      exact (hwc.2 _ hu.1).1
    · obtain ⟨w', hw'L, τ, hτ, hpow, hw'c⟩ := exists_isRpow_mem_analyticFrameSet_centre hWv hβ hO' (hV.1 hR) h1B hwt hwc
      let wl : AnalyticFrameLocus W β := ⟨w', hw'L⟩
      have f1 : (p.N : ℝ) * p.toFun W β wl = - Real.log (w'.v e₁) + Real.log (w'.v e₂) :=
        idealQuotientPresentation_fn_eq_log_generators hWv hW'v hO' hpB wl (hV.1 hR) hw'c h1 h2
      have f2 : (p'.N : ℝ) * p'.toFun W β wl = - Real.log (w'.v e₃) + Real.log (w'.v e₄) :=
        idealQuotientPresentation_fn_eq_log_generators hWv hW'v hO' hp'B wl (hV.1 hR) hw'c h3 h4
      have hmin : p'.toFun W β wl = min (p.toFun W β wl) 0 := congrFun hfn' wl
      have hw'R : w'.R = ⊤ := by rw [hpow.1, hwt]
      have v1 := pt_v_pos w' hw'R n1; have v2 := pt_v_pos w' hw'R n2
      have v3 := pt_v_pos w' hw'R n3; have v4 := pt_v_pos w' hw'R n4
      have key : w'.v ((e₁ * e₄) ^ kk / (e₂ * e₃) ^ kk) ≤ 1 := by
        rw [pt_v_div w' hw'R _ (pow_ne_zero _ (mul_ne_zero n2 n3)), pt_v_pow w' hw'R, pt_v_pow w' hw'R,
          pt_v_mul w' hw'R, pt_v_mul w' hw'R, div_le_one (pow_pos (mul_pos v2 v3) _)]
        apply pow_le_pow_left₀ (mul_pos v1 v4).le
        rw [← Real.log_le_log_iff (mul_pos v1 v4) (mul_pos v2 v3), Real.log_mul v1.ne' v4.ne',
          Real.log_mul v2.ne' v3.ne']
        have hN' : (p'.N : ℝ) = p.N := by exact_mod_cast hN
        rw [hN', hmin] at f2
        have : min (p.toFun W β wl) 0 ≤ p.toFun W β wl := min_le_left _ _
        have hNn : (0 : ℝ) ≤ p.N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left this hNn]
      rw [hpow.2] at key
      by_contra hgt
      rw [not_le] at hgt
      have := Real.one_lt_rpow hgt hτ
      linarith
  refine ⟨isCoherentIdeal_colonIdeal hVv hI₁ hI₂ hpt, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨t, s, -, hs0, e1, e2, -⟩ := hpt R hR
    exact ⟨t / s, colonIdeal_eq_spanIn_div hs0 e1 e2⟩
  · apply isCosupportedIn_colonIdeal hVv hI₁ hI₂ _ (fun R hR => isCoherentIdeal_subset hVv (pull_I (FrameOfVariety.isFrameSupportedIdeal_self hWv hβ)) hR) hpt
    have hc14 := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hVv) (pull_I hJ1) (pull_I hJ4) (pull_C hJ1)).1 (pull_C hJ4)
    exact ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hVv) ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ1) (pull_I hJ4)).1
      ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ1) (pull_I hJ4)).1 hc14).2.2.2.1 kk
  · rintro w ⟨R, hR, hwc⟩
    have hcw : ∃ R ∈ V, w.pt.HasCenter R := ⟨R, hR, hwc⟩
    have hI : IsCoherentIdeal V (maxZeroIdeal W p p' kk) := isCoherentIdeal_colonIdeal hVv hI₁ hI₂ hpt

    have hmul : ∀ R' ∈ V, mulIdeal (maxZeroIdeal W p p' kk) (powIdeal (mulIdeal P₂ P₃) kk) R' = powIdeal (mulIdeal P₁ P₄) kk R' := by
      intro R' hR'
      obtain ⟨t, s, -, hs0, e1, e2, -⟩ := hpt R' hR'
      have hc : maxZeroIdeal W p p' kk R' = spanIn R' {t / s} := colonIdeal_eq_spanIn_div hs0 e1 e2
      rw [mulIdeal_eq_spanIn_mul_of_principal hc e2, e1]
      congr 2
      field_simp
    have n1 := ((ChartProperties.valuationPointAxioms k).norm_ops hVv hI hI₂ hcw).1
    rw [IdealExtension.inorm_congr hmul] at n1
    have hP14 := ((ChartProperties.valuationPointAxioms k).norm_ops hVv (pull_I hJ1) (pull_I hJ4) hcw)
    have hP23 := ((ChartProperties.valuationPointAxioms k).norm_ops hVv (pull_I hJ2) (pull_I hJ3) hcw)
    have hM14 := ((ChartProperties.valuationPointAxioms k).norm_ops hVv ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ1) (pull_I hJ4)).1
      ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ1) (pull_I hJ4)).1 hcw).2.2.1 kk
    have hM23 := ((ChartProperties.valuationPointAxioms k).norm_ops hVv ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ2) (pull_I hJ3)).1
      ((ChartProperties.idealSheafAxioms k).ops (pull_I hJ2) (pull_I hJ3)).1 hcw).2.2.1 kk
    rw [hM14, hP14.1, hM23, hP23.1] at n1
    have np : ∀ {J : IdealSheaf k K}, IsFrameSupportedIdeal W β J → idealNorm V (pullback W J) w.pt = idealNorm W J w.pt := fun hJ =>
      (ChartProperties.valuationPointAxioms k).norm_pull hWv hVv hOV hJ.1 hcw
    rw [np hJ1, np hJ2, np hJ3, np hJ4] at n1
    have q1 := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hWv hβ hJ1 w; have q2 := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hWv hβ hJ2 w
    have q3 := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hWv hβ hJ3 w; have q4 := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hWv hβ hJ4 w
    have hIpos : 0 < idealNorm V (maxZeroIdeal W p p' kk) w.pt := by
      rcases (inorm_nonneg V (maxZeroIdeal W p p' kk) w.pt).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at n1
        exact ((pow_ne_zero _ (mul_pos q1 q4).ne') n1).elim
    have hl := congrArg Real.log n1
    rw [Real.log_mul hIpos.ne' (pow_ne_zero _ (mul_pos q2 q3).ne'), Real.log_pow, Real.log_pow,
      Real.log_mul q2.ne' q3.ne', Real.log_mul q1.ne' q4.ne'] at hl
    have hmin : p'.toFun W β w = min (p.toFun W β w) 0 := congrFun hfn' w
    have hNp : (0 : ℝ) < p.N := by exact_mod_cast hpB.2.2
    have hf : p.toFun W β w = (negLogIdealNorm W p.J₁ w.pt - negLogIdealNorm W p.J₂ w.pt) / p.N := rfl
    have hf' : p'.toFun W β w = (negLogIdealNorm W p'.J₁ w.pt - negLogIdealNorm W p'.J₂ w.pt) / p.N := by
      show (negLogIdealNorm W p'.J₁ w.pt - negLogIdealNorm W p'.J₂ w.pt) / p'.N = _
      rw [hN]
    have hmx : max 0 (p.toFun W β w) = p.toFun W β w - p'.toFun W β w := by
      rw [hmin]; rcases le_total (p.toFun W β w) 0 with h | h
      · rw [max_eq_left h, min_eq_left h]; ring
      · rw [max_eq_right h, min_eq_right h]; ring
    rw [hmx, hf, hf']
    unfold negLogIdealNorm
    field_simp
    linarith

end Foliation.Curves.GlobalStep.GluingBlowupData
