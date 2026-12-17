import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AlgClosedCountableValuedReduction
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardFormConditions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) (ϑ : ℝ≥0)

def IsAdmissible (ρ : ℝ≥0) (E : IntermediateField k Ω) (U c : Ω) (j : ℕ) : Prop :=
  c ∈ E ∧ w (p : Ω) * w (U - c) ^ p ^ j < ϑ * ρ ^ p ^ j

def IsConvergent (U c : Ω) : Prop := c = 0 ∨ (w c = w U ∧ w (U - c) < w U)

def leastIndex (ρ : ℝ≥0) (E : IntermediateField k Ω) (U : Ω) (j : ℕ) : Prop :=
  ∀ i < j, ∀ c', IsAdmissible w p ϑ ρ E U c' i → ∀ b ∈ E, ρ ^ p ^ i ≤ w ((U - c') ^ p ^ i - b)

def affineData (l : IntermediateField k Ω) (U c a : Ω) (j : ℕ) (ρ : ℝ≥0) : Prop :=
  a ∈ l ∧ c ∈ l ∧ (0 < j → IsAdmissible w p ϑ ρ l U c j) ∧ w ((U - c) ^ p ^ j - a) < ρ ^ p ^ j ∧ leastIndex w p ϑ ρ l U j

end

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) (ϑ : ℝ≥0)

def IsAffineOneReducible : Prop :=
  ∀ (E : IntermediateField k Ω) (U τ : Ω) (ρ' : ℝ≥0) (j m' : ℕ), IsIntegral E τ → ρ' < LocalUniformization.dist w U E →
    (∀ τ', aeval τ' (minpoly E τ) = 0 → w (U - τ') ≤ ρ') → (minpoly E τ).natDegree = p ^ j * m' → ¬ p ∣ m' →
    0 < j ∧ ∀ c ∈ E, ρ' * w (U - c) ^ (p ^ j - 1) < LocalUniformization.dist w U E ^ p ^ j →
      ∃ a ∈ E, w ((U - c) ^ p ^ j - a) ≤ ρ' * w (U - c) ^ (p ^ j - 1)

def IsRamifiedReducible : Prop :=
  ∀ (U c c' a : Ω) (j : ℕ), w ((U - c') ^ p ^ j - (a + (c - c') ^ p ^ j)) ≤
    max (w ((U - c) ^ p ^ j - a)) (w (p : Ω) * max (w (U - c)) (w (U - c')) ^ p ^ j)

def IsRootReducible : Prop :=
  ∀ (E : IntermediateField k Ω) (U c a : Ω) (j : ℕ), affineData w p ϑ E U c a j (LocalUniformization.dist w U E) →
    ∀ β, (β - c) ^ p ^ j = a → w (U - β) < LocalUniformization.dist w U E

def IsAffineTwoReducible : Prop :=
  ∀ (E : IntermediateField k Ω) (U c a : Ω) (j : ℕ), LocalUniformization.HasIsomorphicValueGroup w E → affineData w p ϑ E U c a j (LocalUniformization.dist w U E) →
    ∀ G : Polynomial Ω, G ≠ 0 → (∀ i, G.coeff i ∈ E) → G.natDegree < p ^ j →
      ∀ τ, G.eval τ = 0 → LocalUniformization.dist w U E ≤ w (U - τ)

def IsAffineThreeReducible : Prop :=
  ∀ (E : IntermediateField k Ω) (U c a : Ω) (j : ℕ), affineData w p ϑ E U c a j (LocalUniformization.dist w U E) →
    ∀ b ∈ E, LocalUniformization.dist w U E ^ p ^ j ≤ w (a - b ^ p)

def IsResidueReducible : Prop :=
  ∀ (l : IntermediateField k Ω) (C : LocalUniformization.MonomialChart w l) (d : C.Index → Derivation k l Ω), C.IsDual d →
    ∀ (a : l) (δ : ℝ≥0), w (a : Ω) ≤ 1 → w (p : Ω) < δ → (∀ c ∈ l, δ ≤ w ((a : Ω) - c ^ p)) → ∃ i, δ ≤ w (d i a)

def IsConstantReducible : Prop :=
  ∀ (l : IntermediateField k Ω) (U τ : Ω), IsValuedFunctionFieldOverGround k (restrict w l) → Transcendental l U → IsIntegral l τ → w (U - τ) < LocalUniformization.dist w U l →
    ∃ (j : ℕ) (c a : Ω) (f : Polynomial Ω), Desingularization.SemistableReduction.RegularModels.ChartExpansion.Coefficients l f ∧ Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarFromRoots w f a (LocalUniformization.dist w U l ^ p ^ j) ∧
      c ∈ l ∧ (j = 0 → c = 0) ∧ (LocalUniformization.dist w U l = w U → c = 0) ∧ IsConvergent w U c ∧
      affineData w p ϑ (l ⊔ k⟮a⟯) U c a j (LocalUniformization.dist w U l) ∧
      ∀ τ', IsIntegral l τ' → w (U - τ') < LocalUniformization.dist w U l → a ∈ Desingularization.SemistableReduction.RegularModels.ChartExpansion.heightFunction w l ⊔ k⟮τ'⟯

end

def AllConditionsHold (X : ∀ (_ : ℕ) (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → ℝ≥0 → Prop) : Prop :=
  SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => ∀ ϑ : ℝ≥0, w (p : Ω) < ϑ → ϑ < 1 → X p k Ω w ϑ

def AllAffineOneReducible : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => IsAffineOneReducible k Ω w p
def AllRamifiedReducible : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p _ _ Ω _ _ w => IsRamifiedReducible Ω w p
def AllRootReducible : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => IsRootReducible k Ω w p ϑ
def AllAffineTwoReducible : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => IsAffineTwoReducible k Ω w p ϑ
def AllAffineThreeReducible : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => IsAffineThreeReducible k Ω w p ϑ
def AllResidueReducible : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => IsResidueReducible k Ω w p
def AllConstantReducible : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => IsConstantReducible k Ω w p ϑ

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps
