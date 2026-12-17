import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RegularLogCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RealHahnSeriesField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def IsIsometricEmbedding (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) : Prop :=
  η.R = ⊤ ∧ (∀ f, ‖P f‖ = η.v f) ∧ ∀ c : k, η.v (algebraMap k K c) = ((vk c : NNReal) : ℝ)

def NonunitsBoundedAwayFromOne (η : SeminormPoint vk K) (R : Subalgebra vk.integer K) : Prop :=
  ∀ K₀ : Subfield K, IsFieldOfDefinition vk K₀ → ∃ c < 1, ∀ f ∈ nonunitsIn R, f ∈ K₀ → η.v f ≤ c

def IsImageField (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) : Prop := ∀ z, z ∈ L ↔ ∃ f, P f = z

def IsImageChart {η : SeminormPoint vk K} {L : IntermediateField k Ω} (P : K →ₐ[k] Ω) (C : FramedSemistableRing η) (C' : ValuationChart (normValuation Ω) L) : Prop :=
  (C'.R : Set Ω) = P '' (C.R : Set K) ∧ ∃ (hr : C'.r = C.r) (hc : C'.c = C.c) (hs : C'.s = C.d),
    (∀ i, C'.x i = P (C.x (Fin.cast hr i))) ∧ (∀ i, C'.y i = P (C.y (Fin.cast hc i))) ∧
    ∀ i, C'.W i = P (C.W (Fin.cast hs i))

noncomputable def gaussNorm (η : SeminormPoint vk K) {σ : Type} (F : MvPowerSeries σ K) : ℝ := ⨆ d, η.v (coeff d F)

def boundedAlgebraicSeries (η : SeminormPoint vk K) (σ : Type) : Set (MvPowerSeries σ K) :=
  {F | (∃ t, IsBoundedOnPolydisc η (fun _ => 1) F t) ∧ ∃ G : Polynomial (MvPowerSeries σ K), G ≠ 0 ∧
    (∀ i, G.coeff i ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) ∧ G.eval F = 0}

noncomputable def boundedAlgebraicSeriesAlgebra (η : SeminormPoint vk K) (σ : Type) : Subalgebra k (MvPowerSeries σ K) := Algebra.adjoin k (boundedAlgebraicSeries η σ)

def IsIsometricEvaluation (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) {σ : Type} (a : σ → Ω) (ι : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] Ω) : Prop :=
  (∀ f (h : (C f : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ), ι ⟨_, h⟩ = P f) ∧
  (∀ i (h : (X i : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ), ι ⟨_, h⟩ = a i) ∧ ∀ F : boundedAlgebraicSeriesAlgebra η σ, ‖ι F‖ = gaussNorm η F.1

def Represents (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) {σ : Type} (a : σ → Ω) (τ : K → MvPowerSeries σ K) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f, τ f ∈ boundedAlgebraicSeriesAlgebra η σ) ∧ ∀ ι, IsIsometricEvaluation η P a ι → ∀ f (h : τ f ∈ boundedAlgebraicSeriesAlgebra η σ), g (P f) = ι ⟨τ f, h⟩

noncomputable def inverseDeformation (p : LocalPresentation vk K) (f : K) : MvPowerSeries (Fin p.N) K :=
  subst (fun i => if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i) (p.τ f)
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def EmbedsValuedFunctionFields (Ω : Type u) [NormedField Ω] [Algebra k Ω] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], Algebra.trdeg k K < Cardinal.aleph0 →
    ∀ v : Valuation K ℝ≥0, (∀ c : k, v (algebraMap k K c) = vk c) → ∃ P : K →ₐ[k] Ω, ∀ f, ‖P f‖₊ = v f

def PointWithTopRingIsValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : SeminormPoint vk K), η.R = ⊤ →
  (∀ c : k, η.v (algebraMap k K c) = vk c) →
  ∃ v : Valuation K ℝ≥0, (∀ f, (v f : ℝ) = η.v f) ∧ ∀ c : k, v (algebraMap k K c) = vk c

def IntermediateFieldEssFiniteType : Prop := ∀ {K : Type u} [Field K] [Algebra k K], Algebra.EssFiniteType k K →
  ∀ K₀ : IntermediateField k K, Algebra.EssFiniteType k K₀

def ExistsEmbeddedChartOfChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω), IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω)) →
  ∀ C : FramedSemistableRing η, C.IsChart → ∃ C' : ValuationChart (normValuation Ω) L, IsImageChart P C C'

def ExistsChartOfEmbeddedChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω), IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω)) →
  ∀ C' : ValuationChart (normValuation Ω) L, ∃ C : FramedSemistableRing η, C.IsChart ∧ IsImageChart P C C'

def EmbeddedChartCorrespondence : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (C : FramedSemistableRing η) (C' : ValuationChart (normValuation Ω) L), IsIsometricEmbedding η P → IsImageField P L →
  C.s = 0 →
  IsImageChart P C C' → (∀ f, C.IsMonomial f ↔ C'.IsMonomial (P f)) ∧ (∀ f, C.IsAdaptedMonomial f ↔ C'.IsAdaptedMonomial (P f)) ∧
    ∀ A : Subalgebra vk.integer K, C.HasMonomialDenominators A ↔ C'.HasMonomialDenominatorsOver (Algebra.adjoin (groundValuationRing k (normValuation Ω)) (P '' (A : Set K)))

def ChartPropertyPassesToGaussExtension : Prop := ∀ {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω)) → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω) →
  Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T → (∀ i, T i ≠ 0) →
  IsGaussTuple (normValuation Ω) K₀.val T (fun i => ‖T i‖₊) → HasMonomialLocalUniformization (normValuation Ω) K₀ → HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T)

def TorusInvariantIsGaussAlongCharacters : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)), TorusInvariantSetup K₀ χ η A R₀ P →
  ∀ (F : MvPolynomial (Fin j) K₀) (d : Fin j →₀ ℕ),
    η.v ((F.coeff d : K₀) : K) * radiusPow (fun i => η.v (χ i)) d ≤ η.v (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F)

def ChartsFullOfBallInvariantValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω), IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K → IsInvariantUnderEtaleBall η →
  Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω)) →
  ∀ C : ValuationChart (normValuation Ω) L, 0 < C.expNegEps

def IsometricEmbeddingExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s : ℕ} (η : SeminormPoint vk K) (η' : SeminormPoint vk K') (i : K →ₐ[k] K') (v : Fin s → K')
  (c : Fin s → ℝ) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (u : Fin s → Ω), IsIsometricEmbedding η P → IsImageField P L → IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) →
  IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal) →
  ∃ P' : K' →ₐ[k] Ω, IsIsometricEmbedding η' P' ∧ IsImageField P' (adjoinParams L u) ∧ (∀ f, P' (i f) = P f) ∧ ∀ a, P' (v a) = u a

def ExistsIsometricEvaluation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω), EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → ∃ ι, IsIsometricEvaluation η P a ι

def FamilyRepresentedByIsometricAutomorphism : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra vk.integer K) (p : LocalPresentation vk K)
  (e : Fin p.N ↪ Fin N), EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 →
  IsLocalSubalgebra R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ → IsFamilyAt η R₀ S p →
  ∃ g : Ω ≃ₐ[k] Ω, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧ Represents η P (fun i => a (e i)) p.τ g

def RepresentingAutomorphismPreservesHenselization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra vk.integer K) (p : LocalPresentation vk K)
  (e : Fin p.N ↪ Fin N) (g : Ω ≃ₐ[k] Ω), EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ → IsFamilyAt η R₀ S p →
  (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) → Represents η P (fun i => a (e i)) p.τ g →
  g '' henselization (normValuation Ω) (adjoinParams L a) = henselization (normValuation Ω) (adjoinParams L a)

def GroupLawPassesToRepresentingAutomorphism : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra vk.integer K) (p : LocalPresentation vk K)
  (e : Fin p.N ↪ Fin N) (Φ : ParameterFamily L a), EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsIsometricEmbedding η P → IsImageField P L → Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ → IsFamilyAt η R₀ S p →
  Represents η P (fun i => a (e i)) p.τ Φ.g → Φ.HasGroupLaw

def RepresentingAutomorphismPreservesTori : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N j : ℕ} (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (K₀ : IntermediateField k K) (χ : Fin j → K)
  (i₀ : Fin j) (p : LocalPresentation vk K) (e : Fin p.N ↪ Fin N) (Φ : ParameterFamily L a), EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → IsTorusPresentation K₀ χ i₀ p →
  Represents η P (fun i => a (e i)) p.τ Φ.g → Φ.IsTorusAction (K₀.map P) (fun i => P (χ i)) i₀

def StableChartPreservesFamily : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra vk.integer K) (p : LocalPresentation vk K)
  (e : Fin p.N ↪ Fin N) (g : Ω ≃ₐ[k] Ω) (C : FramedSemistableRing η) (C' : ValuationChart (normValuation Ω) L), EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsIsometricEmbedding η P → IsImageField P L →
  Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ → IsFamilyAt η R₀ S p →
  R₀ ≤ C.R → C.HasMonomialDenominators S → C.IsChart → IsImageChart P C C' → (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) →
  Represents η P (fun i => a (e i)) p.τ g → IsStableUnder C' a g → C.PreservesCoordinates p.τ

def InverseRepresentsInverseDeformation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
  (R₀ S : Subalgebra vk.integer K) (p : LocalPresentation vk K) (e : Fin p.N ↪ Fin N) (g : Ω ≃ₐ[k] Ω), EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsIsometricEmbedding η P →
  IsImageField P L → Algebra.EssFiniteType k K → IsGaussTuple (normValuation Ω) L.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ → IsFamilyAt η R₀ S p →
  (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) → Represents η P (fun i => a (e i)) p.τ g → Represents η P (fun i => a (e i)) (inverseDeformation p) g.symm

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
