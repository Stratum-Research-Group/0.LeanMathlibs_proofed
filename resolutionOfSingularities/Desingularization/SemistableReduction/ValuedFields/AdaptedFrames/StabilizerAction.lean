import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

def EquivariantData.connectedComponents {U : UnitData k p η j} (B : EquivariantData U) (N : ℕ) : Set P :=
  {z | ∃ y : U.AA, z = y ∧ ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0}
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def betaStabilizer : Prop := AllUnitData k p fun {_ P _ _ _ _ _ _ η j} _ U => ∀ (B : EquivariantData U) (N : ℕ) (CC : Subring P)
  (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → series j P), (CC : Set P) = B.connectedComponents N →
  IsIsoOver (η.fieldRange : Set P) h → U.IsAction h H σ →
  H (U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
    U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)) → U.stabilizer CC H

def groupAction : Prop := AllUnitData k p fun v U => IsValuedFunctionFieldOverGround k v → IsBroad k v → Nonempty (CurveActionData U) → PolynomialAction k v

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
