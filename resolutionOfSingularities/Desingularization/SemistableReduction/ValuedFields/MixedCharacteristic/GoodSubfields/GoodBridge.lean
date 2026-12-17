import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.UniversalReductionProperties
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

open IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraic_iff {K : IntermediateField k Ω} {n : ℕ} (x : Fin n → K) (h : K) :
    IsAlgebraic (Algebra.adjoin k (Set.range x)) h ↔
      IsAlgebraic (IntermediateField.adjoin k (Set.range fun i => (x i : Ω))) (h : Ω) := by
  have hS : Algebra.adjoin k (Set.range fun i => (x i : Ω)) = (Algebra.adjoin k (Set.range x)).map K.val := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  let f : Algebra.adjoin k (Set.range x) →ₐ[k] Algebra.adjoin k (Set.range fun i => (x i : Ω)) :=
    (K.val.comp (Algebra.adjoin k (Set.range x)).val).codRestrict _ (fun a => by rw [hS]; exact ⟨a, a.2, rfl⟩)
  have hfi : Function.Injective f := fun a b hab => by
    have h1 : ((f a : Algebra.adjoin k (Set.range fun i => (x i : Ω))) : Ω) = (f b : Ω) := by rw [hab]
    exact Subtype.ext (Subtype.ext h1)
  have hfs : Function.Surjective f := fun b => by
    have hb : (b : Ω) ∈ (Algebra.adjoin k (Set.range x)).map K.val := by rw [← hS]; exact b.2
    obtain ⟨a, ha, hab⟩ := hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  rw [← IsFractionRing.isAlgebraic_iff (Algebra.adjoin k (Set.range fun i => (x i : Ω)))
    (IntermediateField.adjoin k (Set.range fun i => (x i : Ω))) Ω]
  constructor
  · intro H
    exact H.ringHom_of_comp_eq (f : _ →+* _) (K.val : K →+* Ω) hfi rfl
  · intro H
    exact IsAlgebraic.of_ringHom_of_comp_eq (f : _ →+* _) (K.val : K →+* Ω) H hfs K.val.injective rfl

theorem semistableReduction_of_goodBasis (w : Valuation Ω ℝ≥0) : SemistableReductionOfGoodBasis k Ω w := by
  intro K n τ E hE
  constructor
  · rintro ⟨hT, hge, d, hd, hb⟩
    have h1 : AlgebraicIndependent k (fun i => (τ i : Ω)) := hT.1.map' (f := K.val) K.val.injective
    have h2 : ∀ h ∈ K, IsAlgebraic (IntermediateField.adjoin k (Set.range fun i => (τ i : Ω))) h := fun h hh =>
      (isAlgebraic_iff (fun i => toField (τ i)) ⟨h, hh⟩).1 (hT.isAlgebraic.isAlgebraic _)
    have h3 : ∀ (i j : Fin n) (t : K), (t : Ω) = (τ j : Ω) → ((d i t : K) : Ω) = if i = j then (τ j : Ω) else 0 := by
      intro i j t ht
      have : t = toField (τ j) := Subtype.ext ht
      rw [this, hd]
      split_ifs <;> rfl
    exact ⟨d, ⟨hE, fun i => (τ i).2.1, h1, h2, fun i => (τ i).2.2, hge, h3, hb⟩⟩
  · rintro ⟨d, hB⟩
    refine ⟨?_, hB.ge, d, ?_, hB.bound⟩
    · rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
      have h1 : AlgebraicIndependent k (K.val ∘ fun i => toField (τ i)) := hB.indep
      exact ⟨AlgebraicIndependent.of_comp K.val h1, ⟨fun h => (isAlgebraic_iff (fun i => toField (τ i)) h).2 (hB.alg h h.2)⟩⟩
    · intro i j
      apply Subtype.ext
      rw [hB.dual i j _ rfl]
      split_ifs <;> rfl

end

theorem semistableReduction_of_uniformGoodBasis : UniformSemistableReductionOfGoodBasis.{u} := fun _ _ _ _ _ _ _ _ _ w _ _ _ => semistableReduction_of_goodBasis w

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
