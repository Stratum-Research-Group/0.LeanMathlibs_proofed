import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ModelExistenceReductions
open IntermediateField Polynomial
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) (ϑ : ℝ≥0)

variable {k Ω} in
def semistableOutput (l : IntermediateField k Ω) (u : Ω) (ψ : Finset (Polynomial Ω)) (f : Ω) (ρ : ℝ≥0) : Prop :=
  OutsidePrimeLocus w l u ψ fun _ C => MemValueSet w C f ρ ∧ C.monomial u

def ReturnsToModel : Prop :=
  ∀ (l : IntermediateField k Ω) (U c c'' a : Ω) (j : ℕ) (ψ : Finset (Polynomial Ω)), Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l U → LeadingTermNeZero ψ → CoefficientFamily l ψ → 0 < j →
    affineData w p ϑ l U c a j (dist w U l) → IsConvergent w U c → IsAdmissible w p ϑ (dist w U l) l U c'' j → IsConvergent w U c'' → w (U - c'') ≤ w (U - c) →
    semistableOutput w l (U - c'') (taylorCoefficients c'' ψ) ((U - c'') ^ p ^ j - (a + (c - c'') ^ p ^ j)) (dist w U l ^ p ^ j) →
    OutsideAffineLocus w l U ψ ((U - c) ^ p ^ j - a) (dist w U l ^ p ^ j)

def IsReducibleOfAffineData : Prop :=
  ∀ (l : IntermediateField k Ω) (u a : Ω) (j : ℕ) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l u → LeadingTermNeZero ψ →
    CoefficientFamily l ψ → 0 < j → affineData w p ϑ l u 0 a j (dist w u l) → (∀ b ∈ l, w b ≠ w u) →
    LiesBelow k Ω w l (fun _ d => p * d ≤ listPotential w l u ψ) →
    semistableOutput w l u ψ (u ^ p ^ j - a) (dist w u l ^ p ^ j)

end

def AllReturnToModel : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => ReturnsToModel k Ω w p ϑ
def ExistsRegularModelOfCenterForAll : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => IsReducibleOfAffineData k Ω w p ϑ

def SubcaseImplication : Prop := ExistsRegularModelOfCenterForAll.{u} → AllRamifiedReducible.{u} → AllReturnToModel.{u} → ExistsRegularModelForAll.{u}

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps
