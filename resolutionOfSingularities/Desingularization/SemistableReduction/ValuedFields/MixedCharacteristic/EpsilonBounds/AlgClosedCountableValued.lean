import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.EpsilonBounds.Epsilon
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationTransfer
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}

theorem epsilon_small_of_valuation
    (hg : (fun {P Q : Prop} (_ : P → Q) => P) (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_standardSemistableRing (k := k) (Ω := Ω) (w := w)))
    (hLocalUniformizationAbove : ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → LocalUniformizationAbove w K) : IsEpsilonSmall k Ω w :=
  epsilon_small (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_standardSemistableRing hg).2.2 (PositiveCharacteristic.MonomialDenominators.hasTranscendenceBasisOfCard_one hg) (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_refine hg) hLocalUniformizationAbove

theorem epsilon_small_of_charP (p : ℕ) [Fact p.Prime] [CharP k p]
    (hg : (fun {P Q : Prop} (_ : P → Q) => P) (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_standardSemistableRing (k := k) (Ω := Ω) (w := w))) :
    IsEpsilonSmall k Ω w :=
  epsilon_small_of_valuation hg (PositiveCharacteristic.MonomialDenominators.hasLocalUniformizationMonomialDenominators_forall p hg)

end

theorem epsilon_pos :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (Ω : Type u) [Field Ω] [CharP Ω p] [Algebra k Ω] [IsAlgClosed Ω]
      (w : Valuation Ω ℝ≥0) (hg : _),
      ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → AdditiveCurves.IsBroad k (restrict w K) →
      ∀ δ : type_of% ((fun (_ : _) => (0 : ℝ≥0)) (PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_standardSemistableRing (k := k) (Ω := Ω) (w := w) hg)), δ < 1 →
        ∃ C : LocalUniformization.MonomialChart w K, δ < C.expNegEpsilon ∧ δ < w (algebraMap k Ω C.π) := by
  intro p _ k _ Ω _ _ _ _ w hg K hK hT δ hδ
  have : CharP k p := (RingHom.charP_iff (algebraMap k Ω) (algebraMap k Ω).injective p).2 inferInstance
  obtain ⟨A, hA, -⟩ := exists_isAffine (w := w) K hK.1 ∅ (by simp)
  obtain ⟨C, -, -, h1, h2⟩ := epsilon_small_of_charP p hg K hK hT A hA ∅ (by simp) δ hδ
  exact ⟨C, h1, h2⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant
