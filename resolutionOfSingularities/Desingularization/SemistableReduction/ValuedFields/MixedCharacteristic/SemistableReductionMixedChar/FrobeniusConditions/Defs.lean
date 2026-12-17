import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Torsion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

def FrobeniusRing : Prop :=
  ∀ (p : ℕ) (O V : Type u) [CommRing O] [CommRing V] [Algebra O V] [IsDomain V], p.Prime → (p : V) ≠ 0 →
    (∀ a : O, ∃ b c : O, a = b ^ p + p * c) → (∀ a : V, ∃ b c : V, a = b ^ p + p * c) →
    ∀ ϖ : O, (p : O) ∣ ϖ ^ p → (∀ x : V, (p : V) ∣ x ^ p → algebraMap O V ϖ ∣ x) →
    ∀ ω : Ω[V⁄O], (p : V) • ω = 0 → ω = 0

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsAlgClosedValued (K : IntermediateField k Ω) : Prop := algClosure K ≤ K

def PthRoots (p : ℕ) (K : IntermediateField k Ω) : Prop := ∀ x ∈ K, ∃ y ∈ K, y ^ p = x

def CountableCondition (K : IntermediateField k Ω) : Prop :=
  letI := closureAlgebra w K
  Subsingleton (Algebra.H1Cotangent (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K))

def RelativeCondition {K K' : IntermediateField k Ω} (h : K ≤ K') : Prop :=
  letI := valuationRingAlgebra w h
  Subsingleton (Algebra.H1Cotangent (IsAdmissibleExtension w K) (IsAdmissibleExtension w K'))

abbrev line (E : IntermediateField k Ω) (t : Ω) : IntermediateField k Ω := E ⊔ k⟮t⟯

theorem le_line (E : IntermediateField k Ω) (t : Ω) : E ≤ line E t := le_sup_left

def TorsionFreeCondition (p : ℕ) : Prop :=
  ∀ K : IntermediateField k Ω, PthRoots p K → FormalSmoothness.TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)

def AlgebraCondition : Prop := ∀ L : IntermediateField k Ω, RelativeCondition w (le_closure L)

def LineCondition : Prop := ∀ E : IntermediateField k Ω, IsAlgClosedValued E → ∀ t : Ω, RelativeCondition w (le_line E t)

def AlgClosedCondition : Prop := ∀ K : IntermediateField k Ω, IsAlgClosedValued K → CountableCondition w K

end

def ReductionToAlgClosed : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => TorsionFreeCondition (k := k) w p

def ReductionToCountable : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => LineCondition (k := k) w → AlgebraCondition (k := k) w → AlgClosedCondition (k := k) w

def ReductionHypotheses : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => LineCondition (k := k) w

def ReductionToSemistable : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => ∀ K : IntermediateField k Ω, CountableCondition w K →
  FormalSmoothness.VanishingFirstHomologyOfQuotient (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
