import Foliation.Curves.GlobalStep.DerivPowerGluedIdeal

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem span_mono_of_le_subalgebra {B O : Subalgebra k F} (h : B ≤ O) {S : Set F} {y : F} (hy : y ∈ Submodule.span B S) :
    y ∈ Submodule.span O S := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
  | smul b x _ hx =>
    have : b • x = (⟨b, h b.2⟩ : O) • x := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem pow_submodule_mem_mul_pow {B O : Subalgebra k F} (hBO : B ≤ O) (M : Submodule B F) (s : F)
    (hM : ∀ x ∈ M, ∃ c ∈ O, x = c * s) : ∀ (e : ℕ), ∀ x ∈ M ^ e, ∃ c ∈ O, x = c * s ^ e
  | 0, x, hx => by
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨algebraMap B F b, hBO b.2, by rw [pow_zero, mul_one]⟩
  | e + 1, x, hx => by
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · obtain ⟨c, hc, rfl⟩ := pow_submodule_mem_mul_pow hBO M s hM e y hy
      obtain ⟨c', hc', rfl⟩ := hM z hz
      exact ⟨c * c', O.mul_mem hc hc', by ring⟩
    · obtain ⟨c, hc, rfl⟩ := hy
      obtain ⟨c', hc', rfl⟩ := hz
      exact ⟨c + c', O.add_mem hc hc', by ring⟩

theorem ideal_pow_mem_mul_pow {A' O : Subalgebra k F} (hle : A' ≤ O) (I : Ideal A') (s : F)
    (hI : ∀ x ∈ I, ∃ c ∈ O, (x : F) = c * s) : ∀ (e : ℕ), ∀ x ∈ I ^ e, ∃ c ∈ O, (x : F) = c * s ^ e
  | 0, x, _ => ⟨x, hle x.2, by rw [pow_zero, mul_one]⟩
  | e + 1, x, hx => by
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · obtain ⟨c, hc, hce⟩ := ideal_pow_mem_mul_pow hle I s hI e y hy
      obtain ⟨c', hc', hce'⟩ := hI z hz
      exact ⟨c * c', O.mul_mem hc hc', by rw [Subalgebra.coe_mul, hce, hce']; ring⟩
    · obtain ⟨c, hc, hce⟩ := hy
      obtain ⟨c', hc', hce'⟩ := hz
      exact ⟨c + c', O.add_mem hc hc', by rw [Subalgebra.coe_add, hce, hce']; ring⟩

variable [Desingularization.PerfectBaseField k]

theorem isValuationSubalgebra_exists_min_generator {O : Subalgebra k F} (hO : IsValuationSubalgebra O) {S : Set F} (hS : S.Finite) (hne : S.Nonempty) :
    ∃ s0 ∈ S, ∀ y ∈ Submodule.span O S, ∃ c ∈ O, y = c * s0 := by
  obtain ⟨g, hg, hgs⟩ := ((ChartProperties.subalgebraSpectrumProperties k).val hO).2.2 S hS hne
  refine ⟨g, hg, fun y hy => ?_⟩
  have : y ∈ spanIn O {g} := hgs ▸ hy
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨d, d.2, by rw [← hd, Subalgebra.smul_def, smul_eq_mul]⟩

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem derivativePowSet_subset_chart (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
    {r : ℕ} (f : Fin r → K) (hf : ∀ i, f i ∈ ch.A) (n : ℕ) : ch.derivativePowSet f n ⊆ ch.A := by
  rintro x ⟨j, -, i, hx⟩
  obtain ⟨y, hy, hye⟩ := (kummerChart_pow_iterate_mem h1 hX hW hV ch (hf i) j).1
  rw [← hye] at hx
  rw [(algebraMap K L).injective hx]; exact hy

theorem pow_mem_derivativePowSet {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (ch : KummerChart D X W V L) {r : ℕ} (f : Fin r → K) (n : ℕ) (i : Fin r) : f i ^ ch.m ∈ ch.derivativePowSet f n := by
  rw [kummerChart_derivativePowSet_eq_iteratePowerSet]; exact ⟨0, Nat.zero_le _, i, by simp [scaledIterate]⟩

theorem isCoherentIdeal_derivPowerClosureIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X)
    (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m)
    (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) (n : ℕ) :
    IsCoherentIdeal V (derivPowerClosureIdeal D X W V m a n) := by
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  apply (ChartProperties.idealSheafAxioms k).loc
  intro R hR
  obtain ⟨L, _, _, _, _, ch, hm', hRA⟩ := exists_kummerChart_of_mem hEx hSp hX hW hV hm hG hR
  obtain ⟨r, f, hf, i, hfi⟩ := exists_finite_isGeneratedOn_ne_zero ha ch.isChart ch.spec_subset
  have hfA : ∀ i, f i ∈ ch.A := fun i => hf.1 ⟨i, rfl⟩
  have hmpA := derivativePowSet_subset_chart h1 hX hW hV ch f hfA n
  have hNA : IsNormal ch.A := fun x hx => ch.isChart.2.2 x hx
  refine ⟨ch.A, Desingularization.LogRegularModels.integralClosureIdeal ch.A (ch.derivativePowSet f n), ch.isChart, hRA, ⟨?_, fun R' hR' => ?_⟩, ?_⟩
  · intro x hx
    exact (I.sub hNA hmpA hx).1
  · rw [derivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV ha ch hm' f hf hR' n, I.span.2.1]
    exact I.loc ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR').2
  · refine ⟨f i ^ ch.m, I.span.2.2.1 (Submodule.subset_span (pow_mem_derivativePowSet ch f n i)), pow_ne_zero _ hfi⟩

theorem powIdeal_subset_derivPowerClosureIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X)
    (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m)
    (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) (n : ℕ) {R : Subalgebra k K}
    (hR : R ∈ V) : powIdeal a m R ⊆ derivPowerClosureIdeal D X W V m a n R := by
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  obtain ⟨L, _, _, _, _, ch, hm', hRA⟩ := exists_kummerChart_of_mem hEx hSp hX hW hV hm hG hR
  obtain ⟨r, f, hf, i, -⟩ := exists_finite_isGeneratedOn_ne_zero ha ch.isChart ch.spec_subset
  rw [derivPowerClosureIdeal_eq_on_kummerChart hEx h1 hX hW hV ha ch hm' f hf hRA n, I.span.2.1]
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
  exact Submodule.smul_mem _ (⟨c, hc⟩ : O) (Submodule.subset_span (pow_mem_derivativePowSet ch f n i0))

end
end Foliation.Curves.GlobalStep
