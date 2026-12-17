import Mathlib
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

universe u₁ u₂ u₃ u₄

def lift : Prop :=
  ∀ (C : Type u₁) [Field C] (vC : Valuation C ℝ≥0)
    (B : Type u₂) (V' : Type u₃) (R : Type u₄) [CommRing B] [CommRing V'] [CommRing R]
    [Algebra vC.integer B] [Algebra vC.integer V'] [Algebra vC.integer R]
    [Algebra B V'] [Algebra B R]
    [IsScalarTower vC.integer B V'] [IsScalarTower vC.integer B R]
    [Module.Flat vC.integer B] [Module.Flat vC.integer V'] [Module.Flat vC.integer R]
    (ϖ π π' : vC.integer),
    ϖ ≠ 0 → π = ϖ * π' → vC (π : C) < vC (ϖ : C) ^ 2 →
    Subsingleton (Algebra.H1Cotangent B V') →
    (∀ x : Ω[V'⁄B], algebraMap vC.integer V' ϖ • x = 0) →
    IsAdicComplete (Ideal.span {algebraMap vC.integer R π}) R →
    ∀ f : V' →ₐ[B] R ⧸ Ideal.span {algebraMap vC.integer R π},
      ∃! F : V' →ₐ[B] R, ∀ (x : V') (r : R),
        Ideal.Quotient.mk (Ideal.span {algebraMap vC.integer R π}) r = f x →
          F x - r ∈ Ideal.span {algebraMap vC.integer R π'}

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting
