import Foliation.AllRanks.Global.FoliationFreePatching.Statements
import Foliation.Curves.GlobalStep.StrongSeeing
import Foliation.Curves.GlobalStep.StrongSeeingNeg

namespace Foliation.AllRanks.Global.FoliationFreePatching
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep Seeing

universe u

theorem div_mem_of_spanIn_singleton_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K}
    (h : spanIn R {a} = spanIn R {b}) (hb : b ≠ 0) : a / b ∈ R := by
  have ha : a ∈ spanIn R {b} := h ▸ mem_spanIn_singleton_self R a
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show a ∈ Submodule.span R {b} from ha)
  have e : a = (r : K) * b := by rw [← hr]; rfl
  rw [e, mul_div_assoc, div_self hb, mul_one]
  exact r.2

theorem presentationValueAtLocalEquation : PresentationValueAtLocalEquation.{u} := by
  intro k K _ _ _ _ W β hWv hβ W' V hW' hV p hp w _hw R hRV hc e₁ e₂ _he₁ _he₂ h1 h2
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hW'v, hMod⟩ := isFrameBlowupModel_isVariety_modif hWv hW'
  obtain ⟨hu1, hu2, -, -, hv⟩ := localEquation_generators_isUnitIn_v_div hWv hW'v hMod.1 hp.1 w (hV.1 hRV) hc h1 h2
  have hmem : e₁ / e₂ ∈ w.pt.R := by rw [div_eq_mul_inv]; exact w.pt.R.mul_mem hu1.1 hu2.2.2
  refine ⟨hmem, ⟨hmem, div_ne_zero hu1.2.1 hu2.2.1, ?_⟩, hv, idealQuotientPresentation_fn_eq_log_generators hWv hW'v hMod.1 hp.1 w (hV.1 hRV) hc h1 h2⟩
  rw [inv_div, div_eq_mul_inv]; exact w.pt.R.mul_mem hu2.1 hu1.2.2

theorem strongSeeingSplits : StrongSeeingSplits.{u} := by
  intro k K _ _ _ _ W β hWv hβ W' V hW' hV p p' hS
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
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

theorem seeingPassesToNormalDominating : SeeingPassesToNormalDominating.{u} := by
  intro k K _ _ _ _ W β hWv hβ W' V hW' hV p hSee V' hV'pt hV'V
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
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

theorem nonnegLocusPreimageEq : NonnegLocusPreimageEq.{u} := by
  intro k K _ _ _ _ W β hWv hβ W' V hW' hV p p' hS V' hV'pt hV'V
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hW'v, hMod⟩ := isFrameBlowupModel_isVariety_modif hWv hW'
  apply Set.Subset.antisymm
  · rintro R' ⟨hR', q', hq', hq'R⟩
    refine ⟨hR', ?_⟩
    obtain ⟨R, hR, hd⟩ := hV'V R' hR'
    refine ⟨R, ⟨hR, ?_⟩, hd⟩
    rcases seesPresentationStrongly_localEquation_mem_or_inv_mem hWv hβ hW'v hMod.1 hV.1 hS hR with ⟨q, hq, hqR⟩ | ⟨q, hq, hqR⟩
    · exact ⟨q, hq, hqR⟩
    · by_cases hqR' : q ∈ R
      · exact ⟨q, hq, hqR'⟩
      · exfalso
        obtain ⟨e₁, e₂, he10, he20, h1, h2, rfl⟩ := hq
        obtain ⟨R₀, hR₀, hd0⟩ := hMod.1 R (hV.1 hR)
        have hRl := Seeing.isLocalSubalgebra_of_mem_isVariety hW'v (hV.1 hR)
        have hl := isLocalSubalgebra_of_isPoint (hV'pt R' hR')
        have h1' := pull_principal_of_dominates hWv p.J₁ hR₀ hRl hl hd0 hd h1
        have h2' := pull_principal_of_dominates hWv p.J₂ hR₀ hRl hl hd0 hd h2
        obtain ⟨f₁, f₂, hf10, hf20, g1, g2, rfl⟩ := hq'
        have a1 : e₁ / f₁ ∈ R' := div_mem_of_spanIn_singleton_eq (h1'.symm.trans g1) hf10
        have a2 : f₂ / e₂ ∈ R' := div_mem_of_spanIn_singleton_eq (g2.symm.trans h2') he20
        have hqR'' : e₁ / e₂ ∈ R' := by
          have : e₁ / e₂ = (e₁ / f₁) * (f₁ / f₂) * (f₂ / e₂) := by field_simp
          rw [this]; exact R'.mul_mem (R'.mul_mem a1 hq'R) a2
        have hnon : (e₁ / e₂)⁻¹ ∈ nonUnits R := ⟨hqR, fun hu => hqR' (by have := hu.2.2; rwa [inv_inv] at this)⟩
        have hnon' := hd.2 hnon
        exact hnon'.2 ⟨hnon'.1, inv_ne_zero (div_ne_zero he10 he20), by rw [inv_inv]; exact hqR''⟩
  · exact (seeingPassesToNormalDominating k K W β hWv hβ W' V hW' hV p hS.1 V' hV'pt hV'V).2.1

theorem strongSeeingNeg : StrongSeeingNeg.{u} := by
  intro k K _ _ _ _ W β hW hβ W' V hW' hV p p' hN hs
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨⟨hpB, hpP⟩, ⟨hp'B, hp'P⟩, hfn⟩ := hs
  have hneg : p.neg.toFun W β = (fun w => - p.toFun W β w) := by
    funext w
    simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.neg]
    ring
  refine ⟨hneg, ⟨⟨hpB.2.1, hpB.1, hpB.2.2⟩, fun R hR => ⟨(hpP R hR).2, (hpP R hR).1⟩⟩,
    ⟨⟨FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp'B.1 hpB.2.1, FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp'B.2.1 hpB.1, hpB.2.2⟩, fun R hR =>
      ⟨principal_pull_mulIdeal hW hW' hV hR (hp'P R hR).1 (hpP R hR).2,
        principal_pull_mulIdeal hW hW' hV hR (hp'P R hR).2 (hpP R hR).1⟩⟩, ?_⟩
  rw [hneg]
  funext w
  have h1 := congrFun hfn w
  simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.negMin] at h1 ⊢
  rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp'B.1 hpB.2.1 w, FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp'B.2.1 hpB.1 w]
  rw [hN] at h1
  set a₁ := negLogIdealNorm W p.J₁ w.pt
  set a₂ := negLogIdealNorm W p.J₂ w.pt
  set a₃ := negLogIdealNorm W p'.J₁ w.pt
  set a₄ := negLogIdealNorm W p'.J₂ w.pt
  set n : ℝ := (p.N : ℝ)
  have e1 : (a₃ + a₂ - (a₄ + a₁)) / n = (a₃ - a₄) / n - (a₁ - a₂) / n := by ring
  rw [e1, h1]
  rcases le_total ((a₁ - a₂) / n) 0 with h | h
  · rw [min_eq_left h, min_eq_right (by linarith : (0 : ℝ) ≤ -((a₁ - a₂) / n))]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith : -((a₁ - a₂) / n) ≤ 0)]
    ring

end Foliation.AllRanks.Global.FoliationFreePatching
