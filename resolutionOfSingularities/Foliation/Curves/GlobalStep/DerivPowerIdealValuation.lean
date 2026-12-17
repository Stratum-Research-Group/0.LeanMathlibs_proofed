import Foliation.Curves.GlobalStep.DerivPowerIdealCoherent

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

def contractToBase (O3 : Subalgebra k L) : Subalgebra k K := O3.comap (IsScalarTower.toAlgHom k K L)

theorem mem_contractToBase {O3 : Subalgebra k L} {x : K} : x ∈ contractToBase (K := K) O3 ↔ algebraMap K L x ∈ O3 := Iff.rfl

theorem isValuationSubalgebra_contractToBase {O3 : Subalgebra k L} (h : IsValuationSubalgebra O3) : IsValuationSubalgebra (contractToBase (K := K) O3) := by
  intro x
  rcases h (algebraMap K L x) with h1 | h1
  · exact Or.inl h1
  · right; rw [mem_contractToBase, map_inv₀]; exact h1

theorem imageInExtension_contractToBase_le (O3 : Subalgebra k L) : imageInExtension (contractToBase (K := K) O3) ≤ O3 := fun y hy => by
  obtain ⟨a, ha, rfl⟩ := mem_imageInExtension.1 hy; exact ha

theorem powSameIntegralClosure_derivPowerClosureIdeal (hEx : KummerChartExists.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) (ch : KummerChart D X W V L) (hm : ch.m = m)
    {r : ℕ} (f : Fin r → K) (hf : IsGeneratedOn ch.A a (Set.range f)) (n : ℕ) :
    PowSameIntegralClosure ch.A' m (ch.derivativeIdeal f n) (ch.extendIdeal (derivPowerClosureIdeal D X W V m a n)) := by
  subst hm
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hδ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation h1 hX hW hV ch
  have hfA : ∀ i, f i ∈ ch.A := fun i => hf.1 ⟨i, rfl⟩
  have hG := kummerChart_localEquation_ne_zero ch
  obtain ⟨i0⟩ := isGeneratedOn_index_nonempty ha ch.isChart ch.spec_subset hf
  set mp := ch.derivativePowSet f n with hmp
  set J : Set L := algebraMap K L '' mp with hJ
  have hA' : ∀ x, x ∈ ch.A' ↔ IsIntegral ch.A x := kummerChart_mem_integralClosure_iff ch

  have hgenJ : ∀ j ≤ n, ∀ i, ((⇑ch.δ)^[j] (algebraMap K L (f i))) ^ ch.m ∈ J := by
    intro j hj i
    refine ⟨_, ?_, algebraMap_scaledIterate_pow D ch.l ch.G ch.m ch.m_pos ch.g ch.g_pow hG ch.δ ch.δ_eq (f i) j⟩
    rw [hmp, kummerChart_derivativePowSet_eq_iteratePowerSet]; exact ⟨j, hj, i, rfl⟩
  have hgenA' : ∀ j i, (⇑ch.δ)^[j] (algebraMap K L (f i)) ∈ ch.A' :=
    fun j i => derivation_iterate_mem' hδ j (kummerChart_algebraMap_mem_integralClosure' ch (hfA i))

  have c1 : idealCarrier (ch.derivativeIdeal f n ^ ch.m) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' J := by
    rintro y ⟨x, hx, rfl⟩
    rw [I.val]
    intro O3 hO3 hA'O3
    let S := iterateGenerators ch.δ (fun i => algebraMap K L (f i)) n
    have hS : S.Finite := by
      have : S ⊆ (fun p : Fin (n + 1) × Fin r => (⇑ch.δ)^[(p.1 : ℕ)] (algebraMap K L (f p.2))) '' Set.univ := by
        rintro y ⟨j, hj, i, rfl⟩; exact ⟨(⟨j, Nat.lt_succ_of_le hj⟩, i), trivial, rfl⟩
      exact (Set.finite_univ.image _).subset this
    obtain ⟨s0, ⟨j0, hj0, i1, rfl⟩, hs0⟩ := isValuationSubalgebra_exists_min_generator hO3 hS ⟨_, 0, Nat.zero_le _, i0, rfl⟩
    have hI : ∀ x ∈ ch.derivativeIdeal f n, ∃ c ∈ O3, (x : L) = c * (⇑ch.δ)^[j0] (algebraMap K L (f i1)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, hj, i, hzi⟩ := hz
        exact hs0 _ (Submodule.subset_span (by rw [hzi]; exact ⟨j, hj, i, rfl⟩))
      | zero => exact ⟨0, O3.zero_mem, by simp⟩
      | add z w _ _ hz hw =>
        obtain ⟨c, hc, hce⟩ := hz
        obtain ⟨c', hc', hce'⟩ := hw
        exact ⟨c + c', O3.add_mem hc hc', by rw [Subalgebra.coe_add, hce, hce']; ring⟩
      | smul b z _ hz =>
        obtain ⟨c, hc, hce⟩ := hz
        exact ⟨b * c, O3.mul_mem (hA'O3 b.2) hc, by rw [smul_eq_mul, Subalgebra.coe_mul, hce]; ring⟩
    obtain ⟨c, hc, hce⟩ := ideal_pow_mem_mul_pow hA'O3 _ _ hI ch.m x hx
    rw [hce]
    have : c * ((⇑ch.δ)^[j0] (algebraMap K L (f i1))) ^ ch.m =
        (⟨c, hc⟩ : O3) • ((⇑ch.δ)^[j0] (algebraMap K L (f i1))) ^ ch.m := by
      rw [Subalgebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hgenJ j0 hj0 i1))

  have c2 : J ⊆ idealCarrier (ch.derivativeIdeal f n ^ ch.m) := by
    rintro y ⟨x, hx, rfl⟩
    rw [hmp] at hx
    obtain ⟨j, hj, i, hxe⟩ := hx
    have hmem : (⟨_, hgenA' j i⟩ : ch.A') ∈ ch.derivativeIdeal f n :=
      Ideal.subset_span (show (⟨_, hgenA' j i⟩ : ch.A') ∈ {x : ch.A' | ∃ j' ≤ n, ∃ i',
        (x : L) = (⇑ch.δ)^[j'] (algebraMap K L (f i'))} from ⟨j, hj, i, rfl⟩)
    refine ⟨(⟨_, hgenA' j i⟩ : ch.A') ^ ch.m, Ideal.pow_mem_pow hmem _, ?_⟩
    rw [SubmonoidClass.coe_pow, hxe]
  have hmpA := derivativePowSet_subset_chart h1 hX hW hV ch f hfA n

  have c3 : J ⊆ idealCarrier (ch.extendIdeal (derivPowerClosureIdeal D X W V ch.m a n)) := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨⟨_, kummerChart_algebraMap_mem_integralClosure' ch (hmpA hx)⟩, Ideal.subset_span ⟨x, ⟨hmpA hx, fun R hR => ?_⟩, rfl⟩, rfl⟩
    rw [derivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV ha ch rfl f hf hR n]
    exact I.span.2.2.1 (Submodule.subset_span (Submodule.subset_span hx))

  have c4 : idealCarrier (ch.extendIdeal (derivPowerClosureIdeal D X W V ch.m a n)) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' J := by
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
    rw [derivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV ha ch rfl f hf hRsp n, I.span.2.1, I.val] at hy
    exact algebraMap_mem_span_of_mem_spanIn (imageInExtension_contractToBase_le O3) (hy _ hval hdom.1)
  have hQ : idealCarrier (ch.extendIdeal (derivPowerClosureIdeal D X W V ch.m a n)) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal (derivPowerClosureIdeal D X W V ch.m a n))) :=
    fun y hy => I.span.2.2.1 (Submodule.subset_span hy)
  have hP : idealCarrier (ch.derivativeIdeal f n ^ ch.m) ⊆ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.derivativeIdeal f n ^ ch.m)) :=
    fun y hy => I.span.2.2.1 (Submodule.subset_span hy)
  unfold PowSameIntegralClosure
  apply Set.Subset.antisymm
  · exact (I.mono le_rfl c1).trans (I.mono le_rfl (c3.trans hQ))
  · exact (I.mono le_rfl c4).trans (I.mono le_rfl (c2.trans hP))

theorem isBracketPowerFamily_derivPowerClosureIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X)
    (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m)
    (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a : IdealSheaf k K} (ha : IsCosupportedInNonGoodLocus D X V a) :
    IsBracketPowerFamily D X W V m a (derivPowerClosureIdeal D X W V m a) := by
  intro n
  refine ⟨isCoherentIdeal_derivPowerClosureIdeal hEx hSp h1 hX hW hV hm hG ha.1 n, fun R hR => powIdeal_subset_derivPowerClosureIdeal hEx hSp h1 hX hW hV hm hG ha.1 n hR,
    fun L _ _ _ _ ch hm' r' f hf => ⟨fun R hR => derivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV ha.1 ch hm' f hf hR n,
      powSameIntegralClosure_derivPowerClosureIdeal hEx h1 hX hW hV ha.1 ch hm' f hf n⟩⟩

end
end Foliation.Curves.GlobalStep
