import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.PreparedCharts
import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure GaussExtensionLiftPreservingCoords (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : List (LocalPresentation k K)) (Am : Subalgebra k K) (C : LogCoordinateSystem η) (h H : K) (i : K →ₐ[k] K') (u : K')
    (m : ℝ) (η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K') (R' : Subalgebra k K') (ψ : LocalPresentation k K') : Prop where
  vars : IsPureTranscendentalExtension i ![u]
  m_pos : 0 < m
  m_lt : m < 1
  xval : ∀ l, η₁'.v (i (C.x l)) = η.v (C.x l)
  gext : IsGaussExtension i ![u] ![m] η η'
  gext₁ : IsGaussExtension i ![u] ![m] η₁ η₁'
  top : η₁.R = ⊤ ∧ η'.R = ⊤ ∧ η₁'.R = ⊤
  invariant_of_mem : ∀ p ∈ P, IsInvariantUnderUnitPolydisc η₁ p.τ
  H_pow : ∃ N : ℕ, H = h ^ N
  pt : IsPoint R'
  cen : η'.HasCenter R'
  cen₁ : η₁'.HasCenter R'
  loc : R' ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k (i '' (Am : Set K) ∪ {u / i H}))
  dom : Desingularization.LogRegularModels.Dominates R' (C.R.map i)
  u_mem : u / i H ∈ Desingularization.LogRegularModels.nonUnits R'
  fam : IsFamilyAt η₁' R' (Algebra.adjoin k (i '' (Am : Set K) ∪ {u / i H})) ψ
  scales : MapsToUnitMultiple R' ψ.τ (i h * (u / i H))
  gauss : ∀ R'' : Subalgebra k K', η'.HasCenter R'' → IsNoetherianRing R'' → PreservesCoeffs ψ.τ R'' →
    ∀ f ∈ R'', η₁'.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η' (ψ.τ f)
  ball : IsInvariantUnderBall η₁'
end
variable (k : Type u) [Field k]

def ExistsPreparedChartSeeing (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K) (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n →
  ∀ Ψ : Finset K, 0 ∉ Ψ → ∃ (A' R₀' Am : Subalgebra k K) (C : LogCoordinateSystem η) (N : ℕ) (x : Fin N → K) (B : SeriesAlgHom k K (Fin N)) (h : K),
    PreparedChart K₀ χ η A P Ψ A' R₀' Am C x B h ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ
def ExistsGaussExtensionLiftOfRadiusPow : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : Desingularization.LogRegularModels.SeminormPoint k K) (A : Subalgebra k K) (P : List (LocalPresentation k K)) (Ψ : Finset K) (A' R₀' Am : Subalgebra k K) (C : LogCoordinateSystem η) (N : ℕ)
  (x : Fin N → K) (B : SeriesAlgHom k K (Fin N)) (h : K), PreparedChart K₀ χ η A P Ψ A' R₀' Am C x B h → ∀ t : ℝ, 0 < t → t < 1 →
  ∃ (N' : ℕ) (H : K) (η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (η' η₁' : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)) (R' : Subalgebra k (RatFunc K)) (ψ : LocalPresentation k (RatFunc K)),
    0 < N' ∧ GaussExtensionLiftPreservingCoords η P Am C h H (IsScalarTower.toAlgHom k K (RatFunc K)) RatFunc.X (t ^ N') η₁ η' η₁' R' ψ
variable [Desingularization.PerfectBaseField k]
def KeptRegularComesFromStableModel : Prop := ∀ (A : LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (η : A.Point) (R : Subalgebra k A.K) (l : List (LocalPresentation k A.K)) (p : A.K)
  (C : LogCoordinateSystem η), A.IsStable s → η.R = ⊤ → IsCenterOnNormalizedBlowup A.F s η R → A.c.IsPresentationWordAt R l → A.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {p} → C.HasMonomialDenominators R → C.IsMonomial p →
  p / ∏ i, C.x i ∈ C.R → (∀ q ∈ l, C.PreservesChart q.τ) →
  ∃ I, A.IsStable I ∧ ∃ ξ, IsCenterOnNormalizedBlowup A.F I η ξ ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal ξ ∧ Desingularization.LogRegularModels.Dominates ξ R
end Desingularization.SemistableReduction.SingularLocusIdeals
