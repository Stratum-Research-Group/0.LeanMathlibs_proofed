import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SharpFamily
open MvPowerSeries
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def ExistsIsometricAutomorphismRepresenting : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω] {N : ℕ} (c : Cardinal.{u}) (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω)
  (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N), IsometriesExtendToAutomorphisms c Ω →
  max (Cardinal.mk K) Cardinal.aleph0 < c → IsIsometricEmbedding η P → IsImageField P L → IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ →
  IsFamily η R₀ S p →
  ∃ g : Ω ≃+* Ω, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧ IsLinkedOnGround k g ∧ ApproxRepresents η P (fun i => a (e i)) p.τ g

def SatisfiesGroupLawOfRepresents : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω] {N : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
  (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (g : Ω ≃+* Ω), IsIsometricEmbedding η P → IsImageField P L →
  IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p → ApproxRepresents η P (fun i => a (e i)) p.τ g → SatisfiesGroupLaw g (overPrimeSubfield L) a

def PreservesSharpClosureOfRepresents : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω] {N : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
  (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (g : Ω ≃+* Ω), IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p → (∀ z, ‖g z‖ = ‖z‖) →
  (∀ i, g (a i) = a i) → IsLinkedOnGround k g → ApproxRepresents η P (fun i => a (e i)) p.τ g →
  g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure (algebraMap k Ω).fieldRange (adjoinTuple L a).toSubfield =
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure (algebraMap k Ω).fieldRange (adjoinTuple L a).toSubfield

end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
