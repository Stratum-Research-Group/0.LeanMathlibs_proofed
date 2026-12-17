import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.Defs
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsUnramified (K : IntermediateField k Ω) (θ : Ω) : Prop :=
  IsIntegral K θ ∧ w θ ≤ 1 ∧
    ∀ a b : Ω, aeval a (minpoly K θ) = 0 → aeval b (minpoly K θ) = 0 → a ≠ b → w (a - b) = 1

def IsInert (K M : IntermediateField k Ω) : Prop :=
  ∀ x ∈ M, w x ≤ 1 → ∀ x', aeval x' (minpoly K x) = 0 → w (x' - x) < 1

def IsFiniteNormalFieldTower (K M : IntermediateField k Ω) : Prop :=
  ∃ g : K[X], g ≠ 0 ∧ M = (adjoin K (g.rootSet Ω)).restrictScalars k

def ExistsSimpleGeneratorOfHenselization : Prop :=
  ∀ L E : IntermediateField k Ω, (E : Set Ω) = henselization w L → simpleGenerator w L E

def ExistsSimpleGeneratorOfUnramified : Prop :=
  ∀ (K : IntermediateField k Ω) (θ : Ω), HasIsomorphicValueGroup w K → IsUnramified w K θ → simpleGenerator w K (K ⊔ k⟮θ⟯)

def ExistsUnramifiedExtension : Prop :=
  ∀ K M : IntermediateField k Ω, HasIsomorphicValueGroup w K → IsFiniteNormalFieldTower K M → ¬ IsInert w K M → ∃ θ ∈ M, θ ∉ K ∧ IsUnramified w K θ

def ExistsKummerExtension (p : ℕ) : Prop :=
  ∀ K M : IntermediateField k Ω, HasIsomorphicValueGroup w K → IsFiniteNormalFieldTower K M → IsInert w K M → K ≠ M →
    ∃ (n : ℕ) (b : Ω), b ∈ M ∧ b ∉ K ∧ KummerExtension.IsKummer w p n K b

def IsFiniteFieldTower : Prop :=
  ∀ K M : IntermediateField k Ω, HasIsomorphicValueGroup w K → IsFiniteNormalFieldTower K M → IsFieldTower w K M

def SemistableReductionAlongStableTowers (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  KummerExtension.simpleGenerator (k := k) w p → ∀ L : IntermediateField k Ω, towerUnion w L

def SemistableReductionAlongAllTowers : Prop := SemistableReductionMixedChar.{u} fun p k _ Ω _ _ w => SemistableReductionAlongStableTowers k Ω w p

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
