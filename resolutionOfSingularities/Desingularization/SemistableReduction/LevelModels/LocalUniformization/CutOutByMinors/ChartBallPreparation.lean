import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure ChartBallPreparation {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (A : Subalgebra vk.integer K)
    (P : List (LocalPresentation vk K)) (Ψ : Finset K) (A' R₀' Am : Subalgebra vk.integer K) (C : FramedSemistableRing η) {N : ℕ} (x : Fin N → K)
    (B : PowerSeriesHom vk K (Fin N)) (h : K) : Prop where
  setup : TorusInvariantSetup K₀ χ η A' R₀' P
  chart : C.IsChart
  le : A ≤ A'
  le' : A' ≤ Am
  ch : GlobalPrincipalization.IsAffineChart Am
  mem : C.R ∈ spec Am
  den0 : ∀ f ∈ A', ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A
  den1 : ∀ f ∈ Am, ∃ b ∈ A', C.IsMonomial b ∧ f * b ∈ A'
  denS : ∀ p ∈ P, ∃ S, IsFamilyAt η R₀' S p ∧ ∀ f ∈ A', ∃ b ∈ S, C.IsMonomial b ∧ f * b ∈ S
  psi : ∀ ψ ∈ Ψ, C.IsMonomial ψ
  f0 : ∃ f ∈ A', η.v f < 1 ∧ C.IsMonomial f
  ball : IsTranslationBall vk B x (fun _ => false)
  std : IsStandardEtale (Set.range x) x Am h
  h_mem : h ∈ Am
  h_mon : C.IsMonomial h
  div : ∀ i, C.x i ∈ Am ∧ h / C.x i ∈ Am
  push : ∀ H : K, H ≠ 0 → MapsCoeffsInto (rescaleBy (fun _ => H) B) Am → ∃ m₀, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ →
    ∀ η₁, IsGaussPointOfBall η B Am m' η₁ → ∀ p ∈ P, IsInvariantUnderUnitPolydisc η₁ p.τ
  T_mem : ∀ p ∈ P, p.T ∈ C.R
end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
