import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalUniformizationThick
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogCoordinateSystem
import Desingularization.HahnEmbedding.HahnEmbedding
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def IsIsometricEmbedding (η : SeminormPoint k K) (P : K →ₐ[k] Ω) : Prop := η.R = ⊤ ∧ ∀ f, ‖P f‖ = η.v f

def MaximalIdealNormBounded (η : SeminormPoint k K) (R : Subalgebra k K) : Prop := ∃ c < 1, ∀ f ∈ nonUnitsIn R, η.v f ≤ c

def IsImageField (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) : Prop := ∀ z, z ∈ L ↔ ∃ f, P f = z

noncomputable def inverseMove (p : LocalPresentation k K) (f : K) : MvPowerSeries (Fin p.N) K :=
  subst (fun i => if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i) (p.τ f)
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def PointIsValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : SeminormPoint k K), η.R = ⊤ →
  ∃ v : Valuation K ℝ≥0, (∀ f, (v f : ℝ) = η.v f) ∧ ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1

def EssFiniteTypeOfIntermediateField : Prop := ∀ {K : Type u} [Field K] [Algebra k K], Algebra.EssFiniteType k K →
  ∀ K₀ : IntermediateField k K, Algebra.EssFiniteType k K₀

def IsometricEmbeddingExtendsToGauss : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s : ℕ} (η : SeminormPoint k K) (η' : SeminormPoint k K') (i : K →ₐ[k] K') (v : Fin s → K')
  (c : Fin s → ℝ) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (u : Fin s → Ω), IsIsometricEmbedding η P → IsImageField P L → IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) →
  IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal) →
  ∃ P' : K' →ₐ[k] Ω, IsIsometricEmbedding η' P' ∧ IsImageField P' (adjoinTuple L u) ∧ (∀ f, P' (i f) = P f) ∧ ∀ a, P' (v a) = u a

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
