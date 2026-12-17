import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.LineFlow
import Desingularization.CompleteValuedFields.SeparableZerosDefs
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames
variable (k : Type u) [Field k] (p : ℕ)

def ForallEtaleLineFlow (X : ∀ {P : Type u} [NormedField P] [Algebra k P] {j : ℕ}, (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Fin j → P →
    (Fin j → MvPowerSeries (Option (Fin j)) P) → Prop) : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (j : ℕ) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j)
    (lam : P) (φ : Fin j → MvPowerSeries (Option (Fin j)) P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → lam ≠ 0 → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) →
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) → (∀ (E : BigIsometricExtension k P) (a a' : Fin j → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E.i : P →+* E.Q) (β m))) → a = a') →
    IsLineFlow β i lam φ → X β i lam φ

def IsOverconvergent {P : Type u} [NormedField P] {j : ℕ} (φ : Fin j → MvPowerSeries (Option (Fin j)) P) : Prop :=
  ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ'

def IsOverconvergentOfGaussPointLift : Prop := ForallEtaleLineFlow k fun {P _ _ j} β i lam φ => ∀ (E : BigIsometricExtension k P) (b₀ : E.Q) (a : Fin j → E.Q),
  (∀ c : P, ‖c‖ ≤ 1 → ‖b₀ - E.i c‖ = 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a →
  (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (β m)) =
    E.i (constantCoeff (β m)) + if m = i then E.i lam * b₀ else 0) → IsOverconvergent φ

def NormBoundedAwayOfNotOverconvergent : Prop := ForallEtaleLineFlow k fun {P _ _ j} β i lam φ => ¬ IsOverconvergent φ → ∀ ρ : ℝ, ρ < 1 → ∃ r : ℝ, r < 1 ∧
  ∀ (b : P) (a : Fin j → P), ‖b‖ < 1 → (∀ m, ‖a m‖ ≤ ρ) →
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = constantCoeff (β m) + if m = i then lam * b else 0) → ‖b‖ ≤ r

end Desingularization.SemistableReduction.ArtinSchreierDiscs
