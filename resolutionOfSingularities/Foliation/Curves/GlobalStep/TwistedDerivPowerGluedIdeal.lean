import Foliation.Curves.GlobalStep.TwistedDerivPowerChartIndependence

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem ideal_pow_mem_span_of_isValuationSubalgebra {A' O : Subalgebra k F} (hle : A' ≤ O) (hO : IsValuationSubalgebra O) (I : Ideal A') (S : Set F)
    (hne : S.Nonempty) (hI : ∀ x ∈ I, (x : F) ∈ Submodule.span O S) :
    ∀ (e : ℕ), ∀ x ∈ I ^ e, (x : F) ∈ Submodule.span O ((fun s => s ^ e) '' S)
  | 0, x, _ => by
    obtain ⟨s, hs⟩ := hne
    have : (x : F) = (⟨x, hle x.2⟩ : O) • (s ^ 0) := by rw [pow_zero, Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  | e + 1, x, hx => by
    rw [pow_succ] at hx
    have key : ∀ s ∈ S, ∀ t ∈ S, s ^ e * t ∈ Submodule.span O ((fun s => s ^ (e + 1)) '' S) := by
      intro s hs t ht
      by_cases hs0 : s = 0
      · by_cases he : e = 0
        · subst he; rw [pow_zero, one_mul]
          have : t = t ^ (0 + 1) := by rw [zero_add, pow_one]
          rw [this]; exact Submodule.subset_span ⟨t, ht, rfl⟩
        · rw [hs0, zero_pow he, zero_mul]; exact Submodule.zero_mem _
      by_cases ht0 : t = 0
      · rw [ht0, mul_zero]; exact Submodule.zero_mem _
      rcases hO (t / s) with h | h
      · have : s ^ e * t = (⟨t / s, h⟩ : O) • s ^ (e + 1) := by
          rw [Subalgebra.smul_def, smul_eq_mul]; field_simp; ring
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
      · rw [inv_div] at h
        have : s ^ e * t = (⟨(s / t) ^ e, O.pow_mem h e⟩ : O) • t ^ (e + 1) := by
          rw [Subalgebra.smul_def, smul_eq_mul]
          show s ^ e * t = (s / t) ^ e * t ^ (e + 1)
          rw [div_pow, pow_succ, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht0)]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · have h1 := ideal_pow_mem_span_of_isValuationSubalgebra hle hO I S hne hI e y hy
      have h2 := hI z hz
      rw [Subalgebra.coe_mul]
      have hmul := Submodule.mul_mem_mul h1 h2
      rw [Submodule.span_mul_span] at hmul
      refine (Submodule.span_le.2 ?_) hmul
      rintro _ ⟨_, ⟨s, hs, rfl⟩, t, ht, rfl⟩
      exact key s hs t ht
    · rw [Subalgebra.coe_add]; exact Submodule.add_mem _ hy hz

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

def twistedDerivPowerClosureIdeal (D : Derivation k K K) (X W V : Model k K) (m : ℕ) (a Iτ : IdealSheaf k K) : IdealSheaf k K := fun R =>
  {x | ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
    (ch : KummerChart D X W V L) (i₀ : Fin ch.r) (r' : ℕ) (f : Fin r' → K), ch.m = m ∧ R ∈ spec ch.A ∧
      (∀ R' ∈ spec ch.A, Iτ R' = spanIn R' {ch.T i₀}) ∧ IsGeneratedOn ch.A a (Set.range f) ∧
      x ∈ Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.twistedDerivativePowSet f i₀))}

theorem twistedDerivPowerClosureIdeal_eq_on_kummerChart (hEx : KummerChartExists.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} {a Iτ : IdealSheaf k K} (hIτ : IsCosupportedInNonGoodLocus D X V Iτ) {L : Type u} [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L) (hm : ch.m = m) (i₀ : Fin ch.r)
    (hI : ∀ R' ∈ spec ch.A, Iτ R' = spanIn R' {ch.T i₀}) {r : ℕ} (f : Fin r → K)
    (hf : IsGeneratedOn ch.A a (Set.range f)) {R : Subalgebra k K} (hR : R ∈ spec ch.A) :
    twistedDerivPowerClosureIdeal D X W V m a Iτ R = Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.twistedDerivativePowSet f i₀)) := by
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  apply Set.Subset.antisymm
  · rintro x ⟨L', _, _, _, _, ch', i₀', r', f', hm', hR', hI', hf', hx⟩
    rw [I.span.2.1] at hx
    refine I.mono le_rfl ?_ hx
    rw [kummerChart_twistedDerivativePowSet_eq_scaledIteratePowerSet, kummerChart_twistedDerivativePowSet_eq_scaledIteratePowerSet]
    exact twistedDerivativePowSet_mem_icl_of_two_l1Charts hEx h1 hX hW hV hIτ ch i₀ hI ch' i₀' hI' (hm'.trans hm.symm) hR hR' f f' hf hf'
  · intro x hx
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, i₀, r, f, hm, hR, hI, hf, hx⟩

theorem exists_kummerChart_generating_of_mem (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m) (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G)
    {Iτ : IdealSheaf k K} (hIτ : IsCosupportedInNonGoodLocus D X V Iτ) (hp : ∀ R ∈ V, IsPrincipalAt Iτ R) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (ch : KummerChart D X W V L) (i₀ : Fin ch.r), ch.m = m ∧ R ∈ spec ch.A ∧
        ∀ R' ∈ spec ch.A, Iτ R' = spanIn R' {ch.T i₀} := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨L0, _, _, _, _, ch0, hm0, hRA0⟩ := exists_kummerChart_of_mem hEx hSp hX hW hV hm hG hR
  obtain ⟨S, hSfin, hSA, ⟨s0, hs0S, hs00⟩, hSgen⟩ := hIτ.1 ch0.A ch0.isChart ch0.spec_subset
  obtain ⟨g, hg⟩ := hp R hR
  have hRloc : IsLocalSubalgebra R := (hb.spec_iff.1 hRA0).1
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 : s0 ∈ Iτ R := by rw [hSgen R hRA0]; exact Submodule.subset_span hs0S
    rw [hg] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    rw [smul_zero] at ha; exact hs00 ha.symm
  obtain ⟨f, hfS, hf0, hfspan⟩ := hb.gen_of_princ hRloc hg0 (by rw [← hSgen R hRA0, hg])
  have hr : ∀ s ∈ S, ∃ r ∈ R, s = r * f := by
    intro s hs
    have h1 : s ∈ spanIn R {f} := by rw [← hfspan]; exact Submodule.subset_span hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨r, r.2, by rw [← hr, Subalgebra.smul_def, smul_eq_mul]⟩
  choose! r hrR hrs using hr
  obtain ⟨h0, hhA, hhU, hT⟩ := hb.spread hRA0 (hSfin.image r) (by rintro _ ⟨s, hs, rfl⟩; exact hrR s hs)
  obtain ⟨hAc, hspecA⟩ := hb.away_chart ch0.isChart hhA hhU.2.1
  set A := away ch0.A h0
  have hRA : R ∈ spec A := by rw [hspecA]; exact ⟨hRA0, hhU⟩
  have hAsub : spec A ⊆ spec ch0.A := by rw [hspecA]; exact fun R' h => h.1
  have hcf : ∀ R' ∈ spec A, Iτ R' = spanIn R' {f} := by
    intro R' hR'
    rw [hSgen R' (hAsub hR')]
    have hAR' : A ≤ R' := (hb.spec_iff.1 hR').2.1
    unfold spanIn; congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      rw [hrs s hs]
      have hrs' : r s ∈ R' := hAR' (hT ⟨s, hs, rfl⟩)
      have : r s * f = (⟨r s, hrs'⟩ : R') • f := by rw [Subalgebra.smul_def, smul_eq_mul]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 hfS)
  obtain ⟨L, i1, i2, i3, i4, ch, hA', hl', hm', hG', e, he⟩ := hEx k K D X W V A hAc
    (fun R' h => ch0.spec_subset (hAsub h)) ch0.l (fun R' h => ch0.isGeneratorAt R' (hAsub h)) ch0.m ch0.m_pos ch0.G
    (fun R' h => ch0.isDeltaLocalEquation R' (hAsub h)) 1 ![f] (fun i => by fin_cases i; exact hf0)
    (fun E _ hE hnZ i => by
      fin_cases i
      exact generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW hV hIτ (ch0.spec_subset (hAsub hE)) hnZ (hcf E hE))
  refine ⟨L, i1, i2, i3, i4, ch, e 0, hm'.trans hm0, hA' ▸ hRA, fun R' hR' => ?_⟩
  rw [he]; exact hcf R' (hA' ▸ hR')

theorem kummerChart_T_mem_chart {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (hV : IsPreGood D X W V) {Iτ : IdealSheaf k K} (hIτ : IsCosupportedInNonGoodLocus D X V Iτ) (ch : KummerChart D X W V L) (i₀ : Fin ch.r)
    (hI : ∀ R' ∈ spec ch.A, Iτ R' = spanIn R' {ch.T i₀}) : ch.T i₀ ∈ ch.A := by
  have := perfectBaseField_of_charZero' k
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩
  refine (ChartProperties.subalgebraSpectrumProperties k).mem_local.2 (fun R' hR' => ?_)
  have : ch.T i₀ ∈ Iτ R' := by rw [hI R' hR']; exact Submodule.subset_span rfl
  exact ((ChartProperties.idealSheafAxioms k).at_pt hVV hIτ.1 (ch.spec_subset hR')).1 this

theorem twistedDerivativePowSet_subset_chart (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
    (i₀ : Fin ch.r) (hT : ch.T i₀ ∈ ch.A) {r : ℕ} (f : Fin r → K) (hf : ∀ i, f i ∈ ch.A) :
    ch.twistedDerivativePowSet f i₀ ⊆ ch.A := by
  rintro x ⟨j, i, hx⟩
  obtain ⟨y, hy, hye⟩ := (kummerChart_pow_iterate_mem h1 hX hW hV ch (hf i) j).2 i₀ hT
  rw [← hye] at hx
  rw [(algebraMap K L).injective hx]; exact hy

theorem pow_mem_twistedDerivativePowSet {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (ch : KummerChart D X W V L) {r : ℕ} (f : Fin r → K) (i₀ : Fin ch.r) (i : Fin r) :
    f i ^ ch.m ∈ ch.twistedDerivativePowSet f i₀ := ⟨0, i, by simp⟩

end
end Foliation.Curves.GlobalStep
