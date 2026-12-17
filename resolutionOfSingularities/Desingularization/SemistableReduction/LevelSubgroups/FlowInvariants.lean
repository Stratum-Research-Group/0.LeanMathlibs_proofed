import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

def FormalGaFlow.flowInvariants {U : FrameSetting k p η j} (B : FormalGaFlow U) (N : ℕ) : Set P :=
  {z | ∃ y : U.AA, z = y ∧ ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0}
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def FlowInvariantsStable : Prop := ForallSetting k p fun {_ P _ _ _ _ _ _ η j} _ U => ∀ (B : FormalGaFlow U) (N : ℕ) (CC : Subring P)
  (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (CC : Set P) = B.flowInvariants N →
  IsIsometryFixing (η.fieldRange : Set P) h → U.IsInducedAction h H σ →
  H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
    U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)) → U.MapsUnitBallIntoBoundedSpan CC H

def HasPolynomialFamilyOfApproxSubring : Prop := ForallSetting k p fun v U => Desingularization.IsRankOneFunctionFieldValuation k v → HasBoundedDerivations k v → Nonempty (ApproxSubringWithCurve U) → HasPolynomialFamily k v

end Desingularization.SemistableReduction.AnalyticFrames
