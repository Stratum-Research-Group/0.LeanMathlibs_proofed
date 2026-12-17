import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def StableChartKeepsFamilyOfThick : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] {N : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω)
  (L : IntermediateField (PrimeField Ω) Ω) (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N)
  (g : Ω ≃ₐ[PrimeField Ω] Ω) (C : LogRegularLocalRing η) (C' : ValuationChart (normValuation Ω) L), IsIsometricEmbedding η P → IsImageOf P L →
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsThick (normValuation Ω) L → IsGaussTuple (normValuation Ω) L.val a 1 →
  η.HasCenterOn R₀ → IsFamily η R₀ S p → C.HasMonomialDenominators S → C'.IsCenterOfFiniteType (groundField k Ω) → IsImageChart P C C' → (∀ z, ‖g z‖ = ‖z‖) →
  ApproxRepresents η P (fun i => a (e i)) p.τ g.toRingEquiv → Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsStableUnderAlgEquiv (groundField k Ω) C' a g → C.PreservesRingAndMonomials p.τ
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
