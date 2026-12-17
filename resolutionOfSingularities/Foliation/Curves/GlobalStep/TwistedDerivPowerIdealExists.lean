import Foliation.Curves.GlobalStep.TwistedDerivPowerGluedIdeal

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem isCoherentIdeal_twistedDerivPowerClosureIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X)
    (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m)
    (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a Iτ : IdealSheaf k K} (ha : IsCoherentIdeal V a) (hIτ : IsCosupportedInNonGoodLocus D X V Iτ)
    (hp : ∀ R ∈ V, IsPrincipalAt Iτ R) : IsCoherentIdeal V (twistedDerivPowerClosureIdeal D X W V m a Iτ) := by
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  apply (ChartProperties.idealSheafAxioms k).loc
  intro R hR
  obtain ⟨L, _, _, _, _, ch, i₀, hm', hRA, hI⟩ := exists_kummerChart_generating_of_mem hEx hSp hX hW hV hm hG hIτ hp hR
  obtain ⟨r, f, hf, i, hfi⟩ := exists_finite_isGeneratedOn_ne_zero ha ch.isChart ch.spec_subset
  have hfA : ∀ i, f i ∈ ch.A := fun i => hf.1 ⟨i, rfl⟩
  have hmpA := twistedDerivativePowSet_subset_chart h1 hX hW hV ch i₀ (kummerChart_T_mem_chart hV hIτ ch i₀ hI) f hfA
  have hNA : IsNormal ch.A := fun x hx => ch.isChart.2.2 x hx
  refine ⟨ch.A, Desingularization.LogRegularModels.integralClosureIdeal ch.A (ch.twistedDerivativePowSet f i₀), ch.isChart, hRA, ⟨?_, fun R' hR' => ?_⟩, ?_⟩
  · intro x hx
    exact (I.sub hNA hmpA hx).1
  · rw [twistedDerivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV hIτ ch hm' i₀ hI f hf hR', I.span.2.1]
    exact I.loc ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR').2
  · exact ⟨f i ^ ch.m, I.span.2.2.1 (Submodule.subset_span (pow_mem_twistedDerivativePowSet ch f i₀ i)), pow_ne_zero _ hfi⟩

theorem powIdeal_subset_twistedDerivPowerClosureIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X)
    (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m)
    (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a Iτ : IdealSheaf k K} (ha : IsCoherentIdeal V a) (hIτ : IsCosupportedInNonGoodLocus D X V Iτ)
    (hp : ∀ R ∈ V, IsPrincipalAt Iτ R) {R : Subalgebra k K} (hR : R ∈ V) :
    powIdeal a m R ⊆ twistedDerivPowerClosureIdeal D X W V m a Iτ R := by
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  obtain ⟨L, _, _, _, _, ch, i₀, hm', hRA, hI⟩ := exists_kummerChart_generating_of_mem hEx hSp hX hW hV hm hG hIτ hp hR
  obtain ⟨r, f, hf, i, -⟩ := exists_finite_isGeneratedOn_ne_zero ha ch.isChart ch.spec_subset
  rw [twistedDerivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV hIτ ch hm' i₀ hI f hf hRA, I.span.2.1]
  intro x hx
  rw [I.val]
  intro O hO hRO
  obtain ⟨s0, ⟨i0, rfl⟩, hs0⟩ := isValuationSubalgebra_exists_min_generator hO (Set.finite_range f) ⟨f i, i, rfl⟩
  have hM : ∀ y ∈ Submodule.span R (a R), ∃ c ∈ O, y = c * f i0 := by
    intro y hy
    have hy' : y ∈ Submodule.span R (Set.range f) := by
      have : Submodule.span R (a R) = Submodule.span R (Set.range f) := by
        rw [hf.2 R hRA]; exact Submodule.span_span
      rwa [this] at hy
    exact hs0 y (span_mono_of_le_subalgebra hRO hy')
  obtain ⟨c, hc, rfl⟩ := pow_submodule_mem_mul_pow hRO _ (f i0) hM m x hx
  rw [← hm']
  have : c * f i0 ^ ch.m = (⟨c, hc⟩ : O) • f i0 ^ ch.m := by rw [Subalgebra.smul_def]; rfl
  rw [this]
  exact Submodule.smul_mem _ (⟨c, hc⟩ : O) (Submodule.subset_span (pow_mem_twistedDerivativePowSet ch f i₀ i0))

theorem powSameIntegralClosure_twistedDerivPowerClosureIdeal (hEx : KummerChartExists.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} {a Iτ : IdealSheaf k K} (ha : IsCoherentIdeal V a) (hIτ : IsCosupportedInNonGoodLocus D X V Iτ)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
    (hm : ch.m = m) (i₀ : Fin ch.r) (hI : ∀ R' ∈ spec ch.A, Iτ R' = spanIn R' {ch.T i₀})
    {r : ℕ} (f : Fin r → K) (hf : IsGeneratedOn ch.A a (Set.range f)) :
    PowSameIntegralClosure ch.A' m (ch.twistedDerivativeIdeal f i₀) (ch.extendIdeal (twistedDerivPowerClosureIdeal D X W V m a Iτ)) := by
  subst hm
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hδ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation h1 hX hW hV ch
  have hfA : ∀ i, f i ∈ ch.A := fun i => hf.1 ⟨i, rfl⟩
  have hT := kummerChart_T_mem_chart hV hIτ ch i₀ hI
  obtain ⟨i0⟩ := isGeneratedOn_index_nonempty ha ch.isChart ch.spec_subset hf
  set mp := ch.twistedDerivativePowSet f i₀ with hmp
  set J : Set L := algebraMap K L '' mp with hJ
  have hgenA' : ∀ (j : ℕ) i, ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f i)) ∈ ch.A' := fun j i =>
    ch.A'.mul_mem (ch.A'.pow_mem (kummerChart_root_mem_of_mem ch i₀ hT) j) (derivation_iterate_mem' hδ j (kummerChart_algebraMap_mem_integralClosure' ch (hfA i)))
  have hgenJ : ∀ (j : ℕ) i, (ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f i))) ^ ch.m ∈ J := by
    intro j i
    obtain ⟨y, -, hye⟩ := (kummerChart_pow_iterate_mem h1 hX hW hV ch (hfA i) j).2 i₀ hT
    exact ⟨y, ⟨j, i, hye⟩, hye⟩

  have c1 : idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ ch.m) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' J := by
    rintro y ⟨x, hx, rfl⟩
    rw [I.val]
    intro O3 hO3 hA'O3
    let S : Set L := {y | ∃ (j : ℕ) (i : Fin r), y = ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f i))}
    have hI' : ∀ x ∈ ch.twistedDerivativeIdeal f i₀, (x : L) ∈ Submodule.span O3 S := by
      intro x hx
      have := mem_span_of_mem_ideal_span hx
      refine span_mono_of_le_subalgebra hA'O3 (Submodule.span_mono ?_ this)
      rintro _ ⟨z, ⟨j, i, hz⟩, rfl⟩; exact ⟨j, i, hz⟩
    have h := ideal_pow_mem_span_of_isValuationSubalgebra hA'O3 hO3 _ S ⟨_, 0, i0, rfl⟩ hI' ch.m x hx
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨j, i, rfl⟩, rfl⟩
    exact hgenJ j i

  have c2 : J ⊆ idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ ch.m) := by
    rintro y ⟨x, ⟨j, i, hxe⟩, rfl⟩
    have hmem : (⟨_, hgenA' j i⟩ : ch.A') ∈ ch.twistedDerivativeIdeal f i₀ :=
      Ideal.subset_span (show (⟨_, hgenA' j i⟩ : ch.A') ∈ {x : ch.A' | ∃ (j' : ℕ) (i' : Fin r),
        (x : L) = ch.t i₀ ^ j' * (⇑ch.δ)^[j'] (algebraMap K L (f i'))} from ⟨j, i, rfl⟩)
    refine ⟨(⟨_, hgenA' j i⟩ : ch.A') ^ ch.m, Ideal.pow_mem_pow hmem _, ?_⟩
    rw [SubmonoidClass.coe_pow, hxe]
  have hmpA := twistedDerivativePowSet_subset_chart h1 hX hW hV ch i₀ hT f hfA

  have c3 : J ⊆ idealCarrier (ch.extendIdeal (twistedDerivPowerClosureIdeal D X W V ch.m a Iτ)) := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨⟨_, kummerChart_algebraMap_mem_integralClosure' ch (hmpA hx)⟩, Ideal.subset_span ⟨x, ⟨hmpA hx, fun R hR => ?_⟩, rfl⟩, rfl⟩
    rw [twistedDerivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV hIτ ch rfl i₀ hI f hf hR]
    exact I.span.2.2.1 (Submodule.subset_span (Submodule.subset_span hx))

  have c4 : idealCarrier (ch.extendIdeal (twistedDerivPowerClosureIdeal D X W V ch.m a Iτ)) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' J := by
    rintro y ⟨x, hx, rfl⟩
    rw [← I.span.1]
    refine Submodule.span_induction (fun z hz => ?_) (Submodule.zero_mem _)
      (fun z w _ _ hz hw => Submodule.add_mem _ hz hw) (fun b z _ hz => Submodule.smul_mem _ b hz) hx
    obtain ⟨y, ⟨hyA, hyR⟩, hzy⟩ := hz
    apply Submodule.subset_span
    rw [hzy, I.val]
    intro O3 hO3 hA'O3
    have hval := isValuationSubalgebra_contractToBase (K := K) hO3
    have hAO : ch.A ≤ contractToBase (K := K) O3 := fun a ha => hA'O3 (kummerChart_algebraMap_mem_integralClosure' ch ha)
    obtain ⟨R, ⟨hRsp, hdom⟩, -⟩ := hb.centre (hb.val hval).1 hAO
    have hy := hyR R hRsp
    rw [twistedDerivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV hIτ ch rfl i₀ hI f hf hRsp, I.span.2.1, I.val] at hy
    exact algebraMap_mem_span_of_mem_spanIn (imageInExtension_contractToBase_le O3) (hy _ hval hdom.1)
  have hQ : idealCarrier (ch.extendIdeal (twistedDerivPowerClosureIdeal D X W V ch.m a Iτ)) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal (twistedDerivPowerClosureIdeal D X W V ch.m a Iτ))) :=
    fun y hy => I.span.2.2.1 (Submodule.subset_span hy)
  have hP : idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ ch.m) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ ch.m)) :=
    fun y hy => I.span.2.2.1 (Submodule.subset_span hy)
  unfold PowSameIntegralClosure
  apply Set.Subset.antisymm
  · exact (I.mono le_rfl c1).trans (I.mono le_rfl (c3.trans hQ))
  · exact (I.mono le_rfl c4).trans (I.mono le_rfl (c2.trans hP))

theorem isTwistedBracketPower_twistedDerivPowerClosureIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X)
    (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m)
    (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a Iτ : IdealSheaf k K} (ha : IsCosupportedInNonGoodLocus D X V a)
    (hIτ : IsCosupportedInNonGoodLocus D X V Iτ) (hp : ∀ R ∈ V, IsPrincipalAt Iτ R) :
    IsTwistedBracketPower D X W V m a Iτ (twistedDerivPowerClosureIdeal D X W V m a Iτ) :=
  ⟨isCoherentIdeal_twistedDerivPowerClosureIdeal hEx hSp h1 hX hW hV hm hG ha.1 hIτ hp, fun R hR => powIdeal_subset_twistedDerivPowerClosureIdeal hEx hSp h1 hX hW hV hm hG ha.1 hIτ hp hR,
    fun L _ _ _ _ ch hm' i₀ hI r' f hf => ⟨fun R hR => twistedDerivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV hIτ ch hm' i₀ hI f hf hR,
      powSameIntegralClosure_twistedDerivPowerClosureIdeal hEx h1 hX hW hV ha.1 hIτ ch hm' i₀ hI f hf⟩⟩

end
end Foliation.Curves.GlobalStep
