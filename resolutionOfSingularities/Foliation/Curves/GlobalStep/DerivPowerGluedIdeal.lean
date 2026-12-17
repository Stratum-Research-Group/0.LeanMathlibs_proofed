import Foliation.Curves.GlobalStep.DerivPowerChartIndependence

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem exists_kummerChart_of_mem (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m) (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G)
    {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (ch : KummerChart D X W V L), ch.m = m ∧ R ∈ spec ch.A := by
  obtain ⟨A, hA, hRA, hAV, ⟨l, hl⟩, ⟨G, hGe⟩⟩ := hSp k K D X W V hX hW hV m hm hG R hR
  obtain ⟨L, i1, i2, i3, i4, ch, hA', -, hm', -⟩ := hEx k K D X W V A hA hAV l hl m hm G hGe 0 Fin.elim0
    (fun i => i.elim0) (fun _ _ _ _ i => i.elim0)
  exact ⟨L, i1, i2, i3, i4, ch, hm', hA' ▸ hRA⟩

theorem exists_finite_isGeneratedOn_ne_zero {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    ∃ (r : ℕ) (f : Fin r → K), IsGeneratedOn A a (Set.range f) ∧ ∃ i, f i ≠ 0 := by
  obtain ⟨S, hS, hSA, ⟨s, hsS, hs0⟩, hgen⟩ := ha A hA hAV
  obtain ⟨r, f, -, hf⟩ := hS.fin_param
  refine ⟨r, f, ⟨hf ▸ hSA, fun R hR => hf ▸ hgen R hR⟩, ?_⟩
  rw [← hf] at hsS
  obtain ⟨i, rfl⟩ := hsS
  exact ⟨i, hs0⟩

theorem isGeneratedOn_index_nonempty {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V)
    {r : ℕ} {f : Fin r → K} (hf : IsGeneratedOn A a (Set.range f)) : Nonempty (Fin r) := by
  have := perfectBaseField_of_charZero' k
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨S, -, -, ⟨s, hsS, hs0⟩, hgen⟩ := ha A hA hAV
  have hT : (⊤ : Subalgebra k K) ∈ spec A := (ChartProperties.subalgebraSpectrumProperties k).top hA.2.1
  have h1 : s ∈ a ⊤ := by rw [hgen _ hT]; exact Submodule.subset_span hsS
  rw [hf.2 _ hT, Set.range_eq_empty] at h1
  have : s ∈ (Submodule.span (⊤ : Subalgebra k K) (∅ : Set K)) := h1
  rw [Submodule.span_empty, Submodule.mem_bot] at this
  exact hs0 this

def derivPowerClosureIdeal (D : Derivation k K K) (X W V : Model k K) (m : ℕ) (a : IdealSheaf k K) (n : ℕ) : IdealSheaf k K := fun R =>
  {x | ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
    (ch : KummerChart D X W V L) (r' : ℕ) (f : Fin r' → K), ch.m = m ∧ R ∈ spec ch.A ∧ IsGeneratedOn ch.A a (Set.range f) ∧
      x ∈ Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.derivativePowSet f n))}

theorem icl_spanIn_subset_of_subset_icl {R : Subalgebra k K} {S S' : Set K} (h : S' ⊆ Desingularization.LogRegularModels.integralClosureIdeal R S) :
    Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R S') ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R S) := by
  have := perfectBaseField_of_charZero' k
  have I := ChartProperties.integralClosureAxioms k
  rw [I.span.2.1, I.span.2.1]
  exact I.mono le_rfl h

theorem derivPowerClosureIdeal_eq_on_kummerChart (hEx : KummerChartExists.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) {L : Type u} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (ch : KummerChart D X W V L) (hm : ch.m = m) {r : ℕ} (f : Fin r → K)
    (hf : IsGeneratedOn ch.A a (Set.range f)) {R : Subalgebra k K} (hR : R ∈ spec ch.A) (n : ℕ) :
    derivPowerClosureIdeal D X W V m a n R = Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.derivativePowSet f n)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨L', _, _, _, _, ch', r', f', hm', hR', hf', hx⟩
    refine icl_spanIn_subset_of_subset_icl ?_ hx
    rw [kummerChart_derivativePowSet_eq_iteratePowerSet, kummerChart_derivativePowSet_eq_iteratePowerSet]
    obtain ⟨i0⟩ := isGeneratedOn_index_nonempty ha ch.isChart ch.spec_subset hf
    exact derivativePowSet_mem_icl_of_two_l1Charts hEx h1 hX hW hV ch ch' (hm'.trans hm.symm) hR hR' f f' hf hf' i0 n
  · intro x hx
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, r, f, hm, hR, hf, hx⟩

end
end Foliation.Curves.GlobalStep
