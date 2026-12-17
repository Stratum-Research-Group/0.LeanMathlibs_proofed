import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
import Desingularization.SemistableReduction.PolydiscInvariance.RegularLocalCharts
import Desingularization.HahnEmbedding.HahnEmbedding
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def IsIsometricEmbedding (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) : Prop := η.R = ⊤ ∧ ∀ f, ‖P f‖ = η.v f

def MaximalIdealNormBounded (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) : Prop := ∃ c < 1, ∀ f ∈ Desingularization.LogRegularModels.nonUnits R, η.v f ≤ c

def IsImageField (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) : Prop := ∀ z, z ∈ L ↔ ∃ f, P f = z

def IsImageChart {η : Desingularization.LogRegularModels.SeminormPoint k K} {L : IntermediateField k Ω} (P : K →ₐ[k] Ω) (C : LogCoordinateSystem η) (C' : MonomialChart (normValuation Ω) L) : Prop :=
  (C'.R : Set Ω) = P '' (C.R : Set K) ∧ ∃ (hr : C'.r = C.r) (hc : C'.c = C.c) (hs : C'.s = C.d),
    (∀ i, C'.x i = P (C.x (Fin.cast hr i))) ∧ (∀ i, C'.y i = P (C.y (Fin.cast hc i))) ∧
    ∀ i, C'.W i = P (C.W (Fin.cast hs i))

noncomputable def gaussNorm (η : Desingularization.LogRegularModels.SeminormPoint k K) {σ : Type} (F : MvPowerSeries σ K) : ℝ := ⨆ d, η.v (coeff d F)

def boundedAlgebraicSeries (η : Desingularization.LogRegularModels.SeminormPoint k K) (σ : Type) : Set (MvPowerSeries σ K) :=
  {F | (∃ t, IsBoundedOnPolydisc η (fun _ => 1) F t) ∧ ∃ G : Polynomial (MvPowerSeries σ K), G ≠ 0 ∧
    (∀ i, G.coeff i ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ) ∧ G.eval F = 0}

noncomputable def boundedAlgebraicSeriesAlgebra (η : Desingularization.LogRegularModels.SeminormPoint k K) (σ : Type) : Subalgebra k (MvPowerSeries σ K) := Algebra.adjoin k (boundedAlgebraicSeries η σ)

def IsIsometricEvaluation (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) {σ : Type} (a : σ → Ω) (ι : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] Ω) : Prop :=
  (∀ f (h : (C f : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ), ι ⟨_, h⟩ = P f) ∧
  (∀ i (h : (X i : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ), ι ⟨_, h⟩ = a i) ∧ ∀ F : boundedAlgebraicSeriesAlgebra η σ, ‖ι F‖ = gaussNorm η F.1

def Represents (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) {σ : Type} (a : σ → Ω) (τ : K → MvPowerSeries σ K) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f, τ f ∈ boundedAlgebraicSeriesAlgebra η σ) ∧ ∀ ι, IsIsometricEvaluation η P a ι → ∀ f (h : τ f ∈ boundedAlgebraicSeriesAlgebra η σ), g (P f) = ι ⟨τ f, h⟩

noncomputable def inverseSeries (p : LocalPresentation k K) (f : K) : MvPowerSeries (Fin p.N) K :=
  subst (fun i => if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i) (p.τ f)
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ValuedFunctionFieldsEmbedIsometrically (Ω : Type u) [NormedField Ω] [Algebra k Ω] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], Algebra.trdeg k K < Cardinal.aleph0 →
    ∀ v : Valuation K ℝ≥0, (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) → ∃ P : K →ₐ[k] Ω, ∀ f, ‖P f‖₊ = v f

def PointIsValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : Desingularization.LogRegularModels.SeminormPoint k K), η.R = ⊤ →
  ∃ v : Valuation K ℝ≥0, (∀ f, (v f : ℝ) = η.v f) ∧ ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1

def IntermediateFieldEssFiniteType : Prop := ∀ {K : Type u} [Field K] [Algebra k K], Algebra.EssFiniteType k K →
  ∀ K₀ : IntermediateField k K, Algebra.EssFiniteType k K₀

def ChartGivesImageChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω), IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  ∀ C : LogCoordinateSystem η, C.IsChart → ∃ C' : MonomialChart (normValuation Ω) L, IsImageChart P C C'

def ChartOfImageComesFromChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω), IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  ∀ C' : MonomialChart (normValuation Ω) L, ∃ C : LogCoordinateSystem η, C.IsChart ∧ IsImageChart P C C'

def ImageChartCorrespondence : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (C : LogCoordinateSystem η) (C' : MonomialChart (normValuation Ω) L), IsIsometricEmbedding η P → IsImageField P L →
  IsImageChart P C C' → (∀ f, C.IsMonomial f ↔ C'.IsMonomial (P f)) ∧ (∀ f, C.IsAdaptedMonomial f ↔ C'.IsAdaptedMonomial (P f)) ∧
    ∀ A : Subalgebra k K, C.HasMonomialDenominators A ↔ C'.HasMonomialDenominatorsOver (A.map P)

def LocalUniformizationOfValuedFunctionFields (n : ℕ) : Prop := ∀ {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω],
  (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) → Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n →
  ∀ K₀ : IntermediateField k Ω, Algebra.EssFiniteType k K₀ → Algebra.trdeg k K₀ ≤ n → HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀

def LocalUniformizationGaussExtension : Prop := ∀ {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω), (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) →
  Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T → (∀ i, T i ≠ 0) →
  IsGaussTuple (normValuation Ω) K₀.val T (fun i => ‖T i‖₊) → HasLocalMonomialization (normValuation Ω) K₀ → HasLocalMonomialization (normValuation Ω) (adjoinTuple K₀ T)

def GaussBoundOfTorusInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K) (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P →
  ∀ (F : MvPolynomial (Fin j) K₀) (d : Fin j →₀ ℕ),
    η.v ((F.coeff d : K₀) : K) * radiusPow (fun i => η.v (χ i)) d ≤ η.v (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F)

def FullOfInvariantBall : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω), IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K → IsInvariantUnderBall η →
  ∀ C : MonomialChart (normValuation Ω) L, 0 < C.infLogJacobianValuation

def IsometricEmbeddingExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K') (i : K →ₐ[k] K') (v : Fin s → K')
  (c : Fin s → ℝ) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (u : Fin s → Ω), IsIsometricEmbedding η P → IsImageField P L → IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) →
  IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal) →
  ∃ P' : K' →ₐ[k] Ω, IsIsometricEmbedding η' P' ∧ IsImageField P' (adjoinTuple L u) ∧ (∀ f, P' (i f) = P f) ∧ ∀ a, P' (v a) = u a

def IsometricEvaluationExists : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω), ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → ∃ ι, IsIsometricEvaluation η P a ι

def FamilyRepresentedByIsometricAut : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K)
  (e : Fin p.N ↪ Fin N), ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 →
  IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ → IsFamilyAt η R₀ S p →
  ∃ g : Ω ≃ₐ[k] Ω, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧ Represents η P (fun i => a (e i)) p.τ g

def RepresentingAutPreservesHenselization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K)
  (e : Fin p.N ↪ Fin N) (g : Ω ≃ₐ[k] Ω), ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ → IsFamilyAt η R₀ S p →
  (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) → Represents η P (fun i => a (e i)) p.τ g →
  g '' Desingularization.henselization (normValuation Ω) (adjoinTuple L a) = Desingularization.henselization (normValuation Ω) (adjoinTuple L a)

def RepresentingAutIsGroupFamily : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K)
  (e : Fin p.N ↪ Fin N) (Φ : IsometricFamily L a), ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ → IsFamilyAt η R₀ S p →
  Represents η P (fun i => a (e i)) p.τ Φ.g → Φ.IsGroupLaw

def RepresentingAutOfTorusIsTorus : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N j : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (K₀ : IntermediateField k K) (χ : Fin j → K)
  (i₀ : Fin j) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (Φ : IsometricFamily L a), ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → IsCoordinateTorus K₀ χ i₀ p →
  Represents η P (fun i => a (e i)) p.τ Φ.g → Φ.IsTorus (K₀.map P) (fun i => P (χ i)) i₀

def StableChartPreservesFamily : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K)
  (e : Fin p.N ↪ Fin N) (g : Ω ≃ₐ[k] Ω) (C : LogCoordinateSystem η) (C' : MonomialChart (normValuation Ω) L), ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ → IsFamilyAt η R₀ S p →
  R₀ ≤ C.R → C.HasMonomialDenominators S → C.IsChart → IsImageChart P C C' → (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) →
  Represents η P (fun i => a (e i)) p.τ g → StableAt C' a g → C.PreservesChart p.τ

def InverseAutRepresentsInverse : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
  (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N) (g : Ω ≃ₐ[k] Ω), ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsIsometricEmbedding η P →
  IsImageField P L → Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ → IsFamilyAt η R₀ S p →
  (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) → Represents η P (fun i => a (e i)) p.τ g → Represents η P (fun i => a (e i)) (inverseSeries p) g.symm

end Desingularization.SemistableReduction.CubeTranslations
