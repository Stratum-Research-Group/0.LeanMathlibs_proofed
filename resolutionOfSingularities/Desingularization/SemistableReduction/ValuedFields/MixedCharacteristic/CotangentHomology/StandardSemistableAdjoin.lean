import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.EtaleSemistableChartAdjoin
open Algebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

attribute [local instance] chartAlgebra

theorem mem_adjoin_of_t {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}
    (C : MonomialChart w K) {n : ℕ} (e : Fin n ≃ C.Index) (τ : Fin n → (restrict w K).integer) (hτ : ∀ j, ((τ j : K) : Ω) = tauConstant w C (e j))
    (i : C.Index) (f : (restrict w K).integer) (hf : ((f : K) : Ω) = C.parameter i) : f ∈ Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (Set.range τ) := by
  have hmem : τ (e.symm i) ∈ Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (Set.range τ) := Algebra.subset_adjoin ⟨_, rfl⟩
  have h := hτ (e.symm i)
  rw [e.apply_symm_apply] at h
  rcases i with a | b | c
  · have hfe : f = τ (e.symm (Sum.inl a)) := Subtype.ext (Subtype.ext (hf.trans h.symm))
    rw [hfe]
    exact hmem
  · have hfe : f = τ (e.symm (Sum.inr (Sum.inl b))) - 1 := by
      apply Subtype.ext
      apply Subtype.ext
      change ((f : K) : Ω) = ((τ (e.symm (Sum.inr (Sum.inl b))) : K) : Ω) - 1
      rw [hf, h]
      change C.y b = 1 + C.y b - 1
      ring
    rw [hfe]
    exact sub_mem hmem (one_mem _)
  · have hfe : f = τ (e.symm (Sum.inr (Sum.inr c))) := Subtype.ext (Subtype.ext (hf.trans h.symm))
    rw [hfe]
    exact hmem

theorem isStandardSemistable_adjoin_t : ReductionImplications.HasPreparation.{u} := by
  intro p _ k _ Ω _ _ _ _ w hg K C H hK _ hH heps hpi n e τ₁ hτ a ha
  have : CharP k p := (RingHom.charP_iff (algebraMap k Ω) (algebraMap k Ω).injective p).2 inferInstance
  have hD := (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_standardSemistableRing hg).2.2
  have hE := PositiveCharacteristic.MonomialDenominators.hasLocalUniformizationMonomialDenominators_forall p hg K hK
  refine ⟨firstCotangentHomology_subsingleton_adjoin_t hD hK.1 hE C e (fun i => toValuationRing (τ₁ i)) (fun j => hτ j), fun x => ?_⟩
  have hx : x ∈ Submodule.span (restrict w K).integer
      (Set.range (KaehlerDifferential.D (Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (Set.range fun i => toValuationRing (τ₁ i))) (restrict w K).integer)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    exact derivation_eq_zero_adjoin_t hD (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_standardSemistableRing hg).1 (PositiveCharacteristic.MonomialDenominators.hasTranscendenceBasisOfCard_one hg) (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_refine hg) hK.1 hE C hH heps hpi
      ((KaehlerDifferential.D (Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (Set.range fun i => toValuationRing (τ₁ i))) (restrict w K).integer).restrictScalars (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w))
      (fun i f hf => (KaehlerDifferential.D (Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (Set.range fun i => toValuationRing (τ₁ i))) (restrict w K).integer).map_algebraMap
        ⟨f, mem_adjoin_of_t C e (fun i => toValuationRing (τ₁ i)) (fun j => hτ j) i f hf⟩) a ha f
  | zero => exact smul_zero _
  | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
  | smul b y _ hy => rw [smul_comm, hy, smul_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
