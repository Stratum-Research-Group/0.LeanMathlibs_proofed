import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

def FormalFlowData.derivationKernel {U : FramedSeriesSetting k p η j} (B : FormalFlowData U) (N : ℕ) : Set P :=
  {z | ∃ y : U.AA, z = y ∧ ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0}
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def StabilizesDerivationKernel : Prop := ForallFrames k p fun {_ P _ _ _ _ _ _ η j} _ U => ∀ (B : FormalFlowData U) (N : ℕ) (CC : Subring P)
  (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (CC : Set P) = B.derivationKernel N →
  IsIsometryFixing (η.fieldRange : Set P) h → U.IsInducedAction h H σ →
  H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
    U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)) → U.StabilizesSubringUnitBall CC H

def PolynomialActionOfStableData : Prop := ForallFrames k p fun v U => IsPFiniteValued k v → HasBoundedDerivations k v → Nonempty (CurveData U) → PolynomialAction k v

end Desingularization.LogResolution.AnalyticFrames
