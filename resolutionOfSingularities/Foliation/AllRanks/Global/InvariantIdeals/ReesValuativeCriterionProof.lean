import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealSumsProducts
import Foliation.Curves.GlobalStep.IntegralClosureOfChart
import Foliation.Curves.GlobalStep.NormalisedValuationOfDVR
import Foliation.Curves.GlobalStep.VeryGoodLocusOverLcLocus
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Aux

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_ne_zero_div_mem_of_isValuationSubalgebra {O : Subalgebra k K} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) (s : Finset K) (hs : ∃ t ∈ s, t ≠ 0) :
    ∃ a ∈ s, a ≠ 0 ∧ ∀ t ∈ s, t / a ∈ O := by
  classical
  set s' := s.filter (· ≠ 0) with hs'
  have hne : s'.Nonempty := by
    obtain ⟨t, ht, ht0⟩ := hs
    exact ⟨t, Finset.mem_filter.2 ⟨ht, ht0⟩⟩
  have key : ∀ u : Finset K, u.Nonempty → (∀ t ∈ u, t ≠ 0) → ∃ a ∈ u, ∀ t ∈ u, t / a ∈ O := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | insert x u hx ih =>
      intro _ h0
      have hx0 : x ≠ 0 := h0 x (Finset.mem_insert_self x u)
      by_cases hu : u.Nonempty
      · obtain ⟨b, hb, hbt⟩ := ih hu (fun t ht => h0 t (Finset.mem_insert_of_mem ht))
        have hb0 : b ≠ 0 := h0 b (Finset.mem_insert_of_mem hb)
        rcases hO (x / b) with hxb | hxb
        · refine ⟨b, Finset.mem_insert_of_mem hb, fun t ht => ?_⟩
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact hxb
          · exact hbt t ht
        · refine ⟨x, Finset.mem_insert_self x u, fun t ht => ?_⟩
          rcases Finset.mem_insert.1 ht with rfl | ht
          · rw [div_self hx0]; exact O.one_mem
          · have e : t / x = t / b * (x / b)⁻¹ := by field_simp
            rw [e]; exact O.mul_mem (hbt t ht) hxb
      · rw [Finset.not_nonempty_iff_eq_empty] at hu
        subst hu
        refine ⟨x, Finset.mem_insert_self x ∅, fun t ht => ?_⟩
        have ht' : t = x := by simpa using ht
        rw [ht', div_self hx0]; exact O.one_mem
  obtain ⟨a, ha, hat⟩ := key s' hne (fun t ht => (Finset.mem_filter.1 ht).2)
  refine ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · rw [ht0, zero_div]; exact O.zero_mem
  · exact hat t (Finset.mem_filter.2 ⟨ht, ht0⟩)

theorem exists_heightOne_prime_not_mem_localizationAt [Desingularization.PerfectBaseField k] {A : Subalgebra k K} (hA : IsAffineChart A) {x : K} (hx : x ∉ A) :
    ∃ (P : Ideal A) (_ : P.IsPrime), P.height = 1 ∧ IsDiscreteValuationRing (localizationAt A P) ∧ x ∉ localizationAt A P := by
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have h1 : ∃ R ∈ spec A, x ∉ R := by
    by_contra h
    push Not at h
    exact hx (hb.mem_local.2 h)
  obtain ⟨R, hR, hxR⟩ := h1
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := ⟨A, hA, hR⟩
  have h2 : ∃ ξ ∈ spec R, IsDiscreteValuationRing ξ ∧ x ∉ ξ := by
    by_contra h
    push Not at h
    exact hxR (((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.krullProperty k).mem hpt).2 h)
  obtain ⟨ξ, hξ, hdvr, hxξ⟩ := h2
  have hξA := hb.trans hR hξ
  have hAξ : A ≤ ξ := ((hb.spec_iff.1 hξA).2).1
  obtain ⟨P, hP, -, hEq, hloc⟩ := hb.atPrime hAξ hξA
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · letI := (Subalgebra.inclusion hAξ).toRingHom.toAlgebra
    haveI := hloc
    have h3 := IsLocalization.AtPrime.ringKrullDim_eq_height P ξ
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h3
    exact_mod_cast h3.symm
  · rw [← hEq]; exact hdvr
  · rw [← hEq]; exact hxξ

theorem valuation_div_nonneg_of_le (μ : AddValuation K (WithTop ℤ)) {g y : K} (hg : g ≠ 0) (h : μ g ≤ μ y) :
    0 ≤ μ (y / g) := by
  obtain ⟨m, hm⟩ := exists_val_eq_coe μ hg
  rw [AddValuation.map_div, hm]
  rw [hm] at h
  cases hy : μ y with
  | top => simp
  | coe n =>
    rw [hy] at h
    have hmn : m ≤ n := by exact_mod_cast h
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
    exact_mod_cast (by omega : (0 : ℤ) ≤ n - m)

end Aux

section Tr

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_comap_fractionFieldIn_iff (C D : Subalgebra k E) (hD : ∀ d ∈ D, d ∈ fractionFieldIn C) (x : fractionFieldIn C) :
    IsIntegral (D.comap (fractionFieldIn C).val) x ↔ IsIntegral D (x : E) := by
  let φ : D.comap (fractionFieldIn C).val →+* D :=
    { toFun := fun y => ⟨((y : fractionFieldIn C) : E), y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ' : D →+* D.comap (fractionFieldIn C).val :=
    { toFun := fun d => ⟨⟨d, hD d d.2⟩, d.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  constructor
  · intro hx
    exact IsIntegral.map_of_comp_eq φ (fractionFieldIn C).val.toRingHom (RingHom.ext fun _ => rfl) hx
  · rintro ⟨p, hpm, hp⟩
    refine ⟨p.map φ', hpm.map φ', ?_⟩
    apply (fractionFieldIn C).val.injective
    rw [Polynomial.eval₂_map, map_zero]
    have h1 := Polynomial.hom_eval₂ p ((algebraMap (D.comap (fractionFieldIn C).val) (fractionFieldIn C)).comp φ')
      (fractionFieldIn C).val.toRingHom x
    have h2 : (fractionFieldIn C).val.toRingHom.comp ((algebraMap (D.comap (fractionFieldIn C).val) (fractionFieldIn C)).comp φ') =
        algebraMap D E := RingHom.ext fun _ => rfl
    rw [h2] at h1
    exact h1.trans hp

end Tr

section Crit

open Statement.CompleteModels

set_option maxHeartbeats 1000000 in

theorem reesValuativeCriterion_holds : ReesValuativeCriterion.{u} := by
  intro k E _ _ _ _ _ _ C hfg hnorm I hI hI0 y hyC H
  classical
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hfg
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨T, hTI, hTfin, hTspan⟩ := hb.fin_span (A := C) (S := I) inferInstance hI
  have hT0 : ∃ t ∈ hTfin.toFinset, t ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨g, hgI, hg0⟩ := hI0
    have hgs : g ∈ spanIn C T := by rw [hTspan]; exact Submodule.subset_span hgI
    have hT0' : spanIn C T = {0} := by
      unfold spanIn
      rw [Submodule.span_eq_bot.2 (fun t ht => h t (hTfin.mem_toFinset.2 ht))]
      simp
    rw [hT0'] at hgs
    exact hg0 hgs
  rw [hIcl.val]
  intro O hO hCO
  obtain ⟨a, haT, ha0, hTa⟩ := exists_ne_zero_div_mem_of_isValuationSubalgebra hO hTfin.toFinset hT0
  rw [Set.Finite.mem_toFinset] at haT
  have haI : a ∈ I := hTI haT
  have haS : a ∈ spanIn C I := Submodule.subset_span haI
  have haC : a ∈ C := hI haI
  have hTa' : ∀ t ∈ T, t / a ∈ O := fun t ht => hTa t (hTfin.mem_toFinset.2 ht)
  by_cases hyO : y / a ∈ O
  · have e : y = (y / a) * a := by field_simp
    rw [e]
    have := Submodule.smul_mem (Submodule.span O I) (⟨y / a, hyO⟩ : O) (Submodule.subset_span haI)
    show y / a * a ∈ Submodule.span O I
    simpa [Subalgebra.smul_def] using this
  exfalso
  have hIT : ∀ x ∈ spanIn C I, x / a ∈ O := by
    intro x hx
    rw [← hTspan] at hx
    change x ∈ Submodule.span C T at hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact hTa' z hz
    | zero => rw [zero_div]; exact O.zero_mem
    | add u v _ _ hu hv => rw [add_div]; exact O.add_mem hu hv
    | smul c z _ hz =>
      change ((c : E) * z) / a ∈ O
      rw [mul_div_assoc]; exact O.mul_mem (hCO c.2) hz
  have hblO : blowupChart C I a ≤ O := by
    apply Algebra.adjoin_le
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact hCO hz
    · exact hIT x (Submodule.subset_span hx)
  have hNO : normalizedBlowupChart C I a ≤ O := by
    intro z hz
    exact Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isNormal_of_isValuationSubalgebra hO z (isIntegral_mono_subalgebra hblO (isIntegral_of_mem_normalizationIn hz))
  have hyN : y / a ∉ normalizedBlowupChart C I a := fun h => hyO (hNO h)
  have hblF : ∀ d ∈ blowupChart C I a, d ∈ fractionFieldIn C := by
    intro d hd
    rw [← fractionFieldIn_blowupChart C I hI a haS]; exact mem_fractionFieldIn_of_mem _ hd
  set B' : Subalgebra k (fractionFieldIn C) := (blowupChart C I a).comap (fractionFieldIn C).val with hB'
  have hB'fg : B'.FG := by
    apply Subalgebra.fg_of_fg_map B' (fractionFieldIn C).val Subtype.val_injective
    have : B'.map (fractionFieldIn C).val = blowupChart C I a := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; exact ⟨⟨z, hblF z hz⟩, hz, rfl⟩
    rw [this]; exact blowupChart_fg C hfg I hI a
  have hB'frac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B' := by
    intro x
    obtain ⟨r, hr, s, hs, hs0, hx⟩ := exists_div_ne_zero_of_mem_fractionFieldIn (x : E) x.2
    refine ⟨⟨r, mem_fractionFieldIn_of_mem C hr⟩, le_blowupChart C I a hr, ⟨s, mem_fractionFieldIn_of_mem C hs⟩, le_blowupChart C I a hs, ?_, ?_⟩
    · intro h; exact hs0 (congrArg Subtype.val h)
    · apply Subtype.ext; simpa using hx
  obtain ⟨hAch, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) hB'fg hB'frac
  set A := normalization B' with hAdef
  have memA : ∀ x : fractionFieldIn C, x ∈ A ↔ (x : E) ∈ normalizedBlowupChart C I a := by
    intro x
    have h1 : x ∈ A ↔ IsIntegral B' x := by
      constructor
      · intro hx
        have hle : A ≤ (integralClosure B' (fractionFieldIn C)).restrictScalars k := by
          apply Algebra.adjoin_le
          intro z hz; exact hz
        exact hle hx
      · intro hx; exact Algebra.subset_adjoin hx
    rw [h1, isIntegral_comap_fractionFieldIn_iff C (blowupChart C I a) hblF x]
    constructor
    · intro hx; exact Algebra.mem_inf.2 ⟨hx, x.2⟩
    · intro hx; exact isIntegral_of_mem_normalizationIn hx
  have hyF : y ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C hyC
  have haF : a ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C haC
  set xK : fractionFieldIn C := ⟨y / a, div_mem hyF haF⟩ with hxK
  have hxA : xK ∉ A := fun h => hyN ((memA xK).1 h)
  obtain ⟨P, hP, hPh, hdvr, hxP⟩ := exists_heightOne_prime_not_mem_localizationAt hAch hxA
  have haN : a ∈ normalizedBlowupChart C I a := le_normalizedBlowupChart C I hI a haS haC
  set aK : fractionFieldIn C := ⟨a, haF⟩ with haK
  set yK : fractionFieldIn C := ⟨y, hyF⟩ with hyK
  have haA : aK ∈ A := (memA aK).2 haN
  have hyA : yK ∈ A := (memA yK).2 (le_normalizedBlowupChart C I hI a haS hyC)
  have haP : (⟨aK, haA⟩ : A) ∈ P := by
    by_contra h
    apply hxP
    have hinv := inv_mem_localizationAt_of_not_mem (⟨aK, haA⟩ : A) h
    have hy' := self_le_localizationAt A P hyA
    have e : xK = yK * aK⁻¹ := by
      apply Subtype.ext
      simp [hxK, hyK, haK, div_eq_mul_inv]
    rw [e]; exact (localizationAt A P).mul_mem hy' hinv
  haveI := hdvr
  have hfracL : ∀ x : fractionFieldIn C, ∃ p ∈ localizationAt A P, ∃ q ∈ localizationAt A P, q ≠ 0 ∧ x = p / q := by
    intro x
    obtain ⟨p, hp, q, hq, hq0, hx⟩ := hAch.2.1 x
    exact ⟨p, self_le_localizationAt A P hp, q, self_le_localizationAt A P hq, hq0, hx⟩
  obtain ⟨ν, hν⟩ := Curves.GlobalStep.exists_isNormalizedValuationOf_of_isDVR (localizationAt A P) hfracL
  have hAc := hb.chart hAch
  have hdiv : IsDivisorial k ν := ⟨Curves.GlobalStep.val_algebraMap_eq_zero_of_isNormalizedValuationOf hν, hν.2, A, hAch.1, hAc.2.2.1, hAch.2.1, P, hP, hPh,
    by rw [hν.1, Curves.GlobalStep.localizationSet_eq_localizationAt hP]⟩
  have hNF : ∀ w ∈ normalizedBlowupChart C I a, w ∈ fractionFieldIn C := fun w hw => mem_field_of_mem_normalizationIn hw
  let e : A ≃+* normalizedBlowupChart C I a :=
    { toFun := fun z => ⟨((z : fractionFieldIn C) : E), (memA z).1 z.2⟩
      invFun := fun w => ⟨⟨w, hNF w w.2⟩, (memA _).2 w.2⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  set Q : Ideal (normalizedBlowupChart C I a) := P.comap e.symm with hQ
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQh : Q.height = 1 := by rw [hQ, RingEquiv.height_comap]; exact hPh
  have haQ : ∀ w : normalizedBlowupChart C I a, (w : E) = a → w ∈ Q := by
    intro w hw
    rw [hQ, Ideal.mem_comap]
    have : e.symm w = ⟨aK, haA⟩ := Subtype.ext (Subtype.ext hw)
    rw [this]; exact haP
  have hO' : valuationRingIn (fractionFieldIn C) ν = (Statement.RationalCharts.localizationAt (normalizedBlowupChart C I a) Q : Set E) := by
    rw [localizationAt_ideal_eq_localizationAt hQp]
    ext z
    constructor
    · rintro ⟨hz, hv⟩
      have h1 : (⟨z, hz⟩ : fractionFieldIn C) ∈ localizationAt A P := by
        have : (⟨z, hz⟩ : fractionFieldIn C) ∈ {f : fractionFieldIn C | 0 ≤ ν f} := hv
        rw [hν.1] at this; exact this
      obtain ⟨p, q, hq, hpq⟩ := (mem_localizationAt_iff_div hP).1 h1
      rw [SetLike.mem_coe, mem_localizationAt_iff_div hQp]
      refine ⟨e p, e q, ?_, ?_⟩
      · intro h
        rw [hQ, Ideal.mem_comap, RingEquiv.symm_apply_apply] at h
        exact hq h
      · have := congrArg Subtype.val hpq
        show z = ((p : fractionFieldIn C) : E) / ((q : fractionFieldIn C) : E)
        simpa using this
    · intro hz
      rw [SetLike.mem_coe, mem_localizationAt_iff_div hQp] at hz
      obtain ⟨p, q, hq, rfl⟩ := hz
      have hzF : ((p : E) / q) ∈ fractionFieldIn C := div_mem (hNF _ p.2) (hNF _ q.2)
      refine ⟨hzF, ?_⟩
      have h1 : (⟨(p : E) / q, hzF⟩ : fractionFieldIn C) ∈ localizationAt A P := by
        rw [mem_localizationAt_iff_div hP]
        refine ⟨e.symm p, e.symm q, ?_, ?_⟩
        · intro h; exact hq (by rw [hQ, Ideal.mem_comap]; exact h)
        · apply Subtype.ext
          simp [e]
      have : (⟨(p : E) / q, hzF⟩ : fractionFieldIn C) ∈ {f : fractionFieldIn C | 0 ≤ ν f} := by rw [hν.1]; exact h1
      exact this
  have hRees : IsReesValuation C I ν := ⟨hdiv, a, haS, ha0, Q, hQp, hQh, haQ, hO'⟩
  obtain ⟨g, hgI, hgF, hyF', hgy⟩ := H ν hRees
  apply hxP
  have hmemL : ∀ w : fractionFieldIn C, 0 ≤ ν w → w ∈ localizationAt A P := by
    intro w hw
    have : w ∈ {f : fractionFieldIn C | 0 ≤ ν f} := hw
    rw [hν.1] at this; exact this
  apply hmemL
  have hgaN : g / a ∈ normalizedBlowupChart C I a :=
    blowupChart_le_normalizedBlowupChart C I hI a haS (div_mem_blowupChart C I a (Submodule.subset_span hgI))
  set gaK : fractionFieldIn C := ⟨g / a, div_mem hgF haF⟩ with hgaK
  have hga0 : 0 ≤ ν gaK := by
    have h1 := self_le_localizationAt A P ((memA gaK).2 hgaN)
    have : gaK ∈ {f : fractionFieldIn C | 0 ≤ ν f} := by rw [hν.1]; exact h1
    exact this
  by_cases hg0 : g = 0
  · have hgz : (⟨g, hgF⟩ : fractionFieldIn C) = 0 := Subtype.ext hg0
    rw [hgz, AddValuation.map_zero, top_le_iff, AddValuation.top_iff] at hgy
    have hy0 : y = 0 := congrArg Subtype.val hgy
    have : xK = 0 := Subtype.ext (by simp [hxK, hy0])
    rw [this, AddValuation.map_zero]; exact le_top
  · have hgK0 : (⟨g, hgF⟩ : fractionFieldIn C) ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
    have h2 := valuation_div_nonneg_of_le ν hgK0 hgy
    have e : xK = gaK * ((⟨y, hyF'⟩ : fractionFieldIn C) / ⟨g, hgF⟩) := by
      apply Subtype.ext
      simp [hxK, hgaK]
      field_simp
    rw [e]
    exact val_nonneg_mul ν hga0 h2

theorem integralClosureStableIffRees : IntegralClosureStableIffRees.{u} := integralClosureStableIffRees_of_reesValuativeCriterion reesValuativeCriterion_holds

theorem integralClosureStableOfPowerEq : IntegralClosureStableOfPowerEq.{u} := integralClosureStableOfPowerEq_of_reesValuativeCriterion reesValuativeCriterion_holds

end Crit

end Foliation.AllRanks.Global.InvariantIdeals
