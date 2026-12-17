import Desingularization.SemistableReduction.PolydiscInvariance.Directions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
structure PreparedChart {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A : Subalgebra k K)
    (P : List (LocalPresentation k K)) (Ψ : Finset K) (A' R₀' Am : Subalgebra k K) (C : LogCoordinateSystem η) {N : ℕ} (x : Fin N → K)
    (B : SeriesAlgHom k K (Fin N)) (h : K) : Prop where
  setup : TorusInvariantData K₀ χ η A' R₀' P
  chart : C.IsChart
  le : A ≤ A'
  le' : A' ≤ Am
  ch : Desingularization.LogRegularModels.IsAffineChart Am
  mem : C.R ∈ Desingularization.LogRegularModels.spec Am
  den0 : ∀ f ∈ A', ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A
  den1 : ∀ f ∈ Am, ∃ b ∈ A', C.IsMonomial b ∧ f * b ∈ A'
  denS : ∀ p ∈ P, ∃ S, IsFamilyAt η R₀' S p ∧ ∀ f ∈ A', ∃ b ∈ S, C.IsMonomial b ∧ f * b ∈ S
  psi : ∀ ψ ∈ Ψ, C.IsMonomial ψ
  f0 : ∃ f ∈ A', η.v f < 1 ∧ C.IsMonomial f
  ball : IsCoordinateBall k B x (fun _ => false)
  std : IsStandardEtale x Am h
  h_mem : h ∈ Am
  h_mon : C.IsMonomial h
  div : ∀ i, C.x i ∈ Am ∧ h / C.x i ∈ Am
  push : ∀ H : K, H ≠ 0 → PreservesCoeffs (rescaleSeries (fun _ => H) B) Am → ∃ m₀, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ →
    ∀ η₁, IsGaussPointOfBall η B Am m' η₁ → ∀ p ∈ P, IsInvariantUnderUnitPolydisc η₁ p.τ
  T_mem : ∀ p ∈ P, p.T ∈ C.R
end
end Desingularization.SemistableReduction.SingularLocusIdeals
