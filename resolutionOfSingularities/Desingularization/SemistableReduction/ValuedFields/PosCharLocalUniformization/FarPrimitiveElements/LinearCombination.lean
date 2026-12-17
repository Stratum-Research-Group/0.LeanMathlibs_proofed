import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ValuationInvariants
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.FarPrimitiveElement
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem mem_Ioc {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (lam : k)
    (h : w (algebraMap k Ω lam) ≤ 1) : lam ∈ valuationRing k w :=
  (Valuation.mem_integer_iff _ _).2 (by simpa using h)

theorem aeval_linear {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (lam : valuationRing k w)
    (u v : Ω) : MvPolynomial.aeval ![u, v]
      (MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1 : MvPolynomial (Fin 2) (valuationRing k w)) =
      u + algebraMap k Ω (lam : k) * v := by
  have hc : algebraMap (valuationRing k w) Ω lam = algebraMap k Ω (lam : k) := rfl
  simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  try rfl

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.FarPrimitiveElement
