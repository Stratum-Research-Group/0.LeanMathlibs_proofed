import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure ChartBallPreparation {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (A : Subalgebra k K)
    (P : List (LocalPresentation k K)) (Ψ : Finset K) (A' R₀' Am : Subalgebra k K) (C : LogRegularLocalRing η) {N : ℕ} (x : Fin N → K)
    (B : PowerSeriesHom k K (Fin N)) (h : K) : Prop where
  setup : TorusInvariantData K₀ χ η A' R₀' P
  chart : C.IsChart
  le : A ≤ A'
  le' : A' ≤ Am
  ch : GlobalPresentations.IsAffineChart Am
  mem : C.R ∈ spec Am
  den0 : ∀ f ∈ A', ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A
  den1 : ∀ f ∈ Am, ∃ b ∈ A', C.IsMonomial b ∧ f * b ∈ A'
  denS : ∀ p ∈ P, ∃ S, IsFamily η R₀' S p ∧ ∀ f ∈ A', ∃ b ∈ S, C.IsMonomial b ∧ f * b ∈ S
  psi : ∀ ψ ∈ Ψ, C.IsMonomial ψ
  f0 : ∃ f ∈ A', η.v f < 1 ∧ C.IsMonomial f
  ball : IsTranslationBall k B x (fun _ => false)
  std : IsInPowerConductor x Am h
  h_mem : h ∈ Am
  h_mon : C.IsMonomial h
  div : ∀ i, C.x i ∈ Am ∧ h / C.x i ∈ Am
  push : ∀ H : K, H ≠ 0 → Preserves (rescaleFamily (fun _ => H) B) Am → ∃ m₀, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ →
    ∀ η₁, IsGaussPointOfBall η B Am m' η₁ → ∀ p ∈ P, IsInvariantUnderUnitPolydisc η₁ p.τ
  T_mem : ∀ p ∈ P, p.T ∈ C.R
def PreservedByExtensionsAndTorus (P : List (LocalPresentation k K)) (i : K →ₐ[k] K') (u : K') {η' : SeminormPoint k K'} (C' : LogRegularLocalRing η') : Prop :=
  (∀ p ∈ P, ∃ τ' : PowerSeriesHom k K' (Fin p.N), IsConstantCoeffSection τ' ∧ IsExtensionFixing i ![u] p.τ τ' ∧ C'.PreservesRingAndMonomials τ') ∧
  ∃ τ' : PowerSeriesHom k K' Unit, IsConstantCoeffSection τ' ∧ (∀ f, τ' (i f) = C (i f)) ∧ τ' u = C u * (1 + X ()) ∧ C'.PreservesRingAndMonomials τ'
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
