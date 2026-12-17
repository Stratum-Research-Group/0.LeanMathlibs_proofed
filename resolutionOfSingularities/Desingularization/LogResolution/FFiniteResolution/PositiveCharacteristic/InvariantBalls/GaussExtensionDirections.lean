import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageCharts
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def IsImageDirection (P : K →ₐ[k] Ω) {L : IntermediateField k Ω} (α : PowerSeriesHom k K Unit) (Ax : CoordinateTranslation L) : Prop :=
  ∀ (f : K) (z : L), (z : Ω) = P f → ∀ n : ℕ, ((PowerSeries.coeff n (Ax.τ z) : L) : Ω) = P (coeff (Finsupp.single () n) (α f))
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def SetupProperties : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : SeminormPoint k K) (A R₀ : Subalgebra k K) (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P →
  Algebra.EssFiniteType k K ∧ IsLocalSubalgebra R₀ ∧ MaximalIdealNormBounded η R₀ ∧ A ≤ R₀ ∧ (∀ f ∈ A, η.v f ≤ 1) ∧
  ∀ R : Subalgebra k K, η.HasCenterOn R → A ≤ R → R₀ ≤ R

def FamilyExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ} (η : SeminormPoint k K) (η' : SeminormPoint k K')
  (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (τ' : PowerSeriesHom k K' (Fin p.N)),
  IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → η.R = ⊤ → IsLocalSubalgebra R₀ → η.HasCenterOn R₀ → MaximalIdealNormBounded η R₀ →
  IsFamily η R₀ S p → IsExtensionFixing i v p.τ τ' →
  ∃ (hid : ∀ f, constantCoeff (τ' f) = f) (hT : τ' (i p.T) = C (i p.T)) (R₀' : Subalgebra k K'),
    IsLocalSubalgebra R₀' ∧ η'.HasCenterOn R₀' ∧ MaximalIdealNormBounded η' R₀' ∧
    IsFamily η' R₀' (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) ⟨p.N, τ', hid, i p.T, p.ε, hT⟩ ∧
    i '' (R₀ : Set K) ⊆ R₀' ∧ (∀ a, v a ∈ R₀') ∧
    ∀ R : Subalgebra k K', η'.HasCenterOn R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
