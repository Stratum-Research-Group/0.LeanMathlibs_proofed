import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageChartsOverPrimeField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CharPReduction
import Desingularization.LogResolution.StableTranslationCharts.StableChartDescentAllGrounds
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]
abbrev PrimeField (Ω : Type u) [NormedField Ω] : Type u := (⊥ : Subfield Ω)
def groundField (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] : Subfield Ω := (algebraMap k Ω).fieldRange
def IsImageOf (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω) : Prop := ∀ z, z ∈ L ↔ ∃ f, P f = z
def imageSubalgebra (P : K →ₐ[k] Ω) (A : Subalgebra k K) : Subalgebra (PrimeField Ω) Ω :=
  { (A.map P).toSubring.toSubsemiring with
    algebraMap_mem' := fun c => by
      obtain ⟨x, hx⟩ := (bot_le : (⊥ : Subfield Ω) ≤ (algebraMap k Ω).fieldRange) c.2
      exact ⟨algebraMap k K x, A.algebraMap_mem x, (P.commutes x).trans hx⟩ }
def IsImageChart {η : SeminormPoint k K} {L : IntermediateField (PrimeField Ω) Ω} (P : K →ₐ[k] Ω) (C : LogRegularLocalRing η) (C' : ValuationChart (normValuation Ω) L) : Prop :=
  (C'.R : Set Ω) = P '' (C.R : Set K) ∧ ∃ hr : C'.r = C.r, ∀ i, C'.x i = P (C.x (Fin.cast hr i))
def IsImageDirection (P : K →ₐ[k] Ω) {L : IntermediateField (PrimeField Ω) Ω} (α : PowerSeriesHom k K Unit) (τ : L → PowerSeries L) : Prop :=
  ∀ (f : K) (z : L), (z : Ω) = P f → ∀ n : ℕ,
    ((PowerSeries.coeff n (τ z) : L) : Ω) = P (coeff (Finsupp.single () n) (α f))
end
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def SetupImageIsAffineOverGround : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (A R₀ : Subalgebra k K)
  (Ps : List (LocalPresentation k K)) (P : K →ₐ[k] Ω), TorusInvariantData K₀ χ η A R₀ Ps → IsIsometricEmbedding η P →
  IsImageOf P (adjoinTuple (overPrimeSubfield (K₀.map P)) fun i => P (χ i)) ∧ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsGround (normValuation Ω) (groundField k Ω) (overPrimeSubfield (K₀.map P)) ∧
  AlgebraicIndependent (overPrimeSubfield (K₀.map P)) (fun i => P (χ i)) ∧
  IsAffineModel (groundField k Ω) (normValuation Ω) (adjoinTuple (overPrimeSubfield (K₀.map P)) fun i => P (χ i)) (imageSubalgebra P A)
def LocalMonomializationOverGroundOfCharP : Prop := (∀ m, LocalUniformizationThickOfDimLEOfCharP.{u} (ringExpChar k) m) → ∀ {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (g : Subfield Ω) (K₀ : IntermediateField (PrimeField Ω) Ω),
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsGround (normValuation Ω) g K₀ → HasLocalMonomializationAtThick g (normValuation Ω) K₀
def ImageIsThickOfBallInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω), IsIsometricEmbedding η P → IsImageOf P L → IsInvariantUnderEtaleBall η →
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsThick (normValuation Ω) L
def FamilyGivesAmbientFamily : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω] {N : ℕ} (c : Cardinal.{u}) (η : SeminormPoint k K) (P : K →ₐ[k] Ω)
  (L : IntermediateField (PrimeField Ω) Ω) (a : Fin N → Ω) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N),
  IsLargeHahnFieldOfCard (PrimeField Ω) Ω c → max (Cardinal.mk K) Cardinal.aleph0 < c → IsIsometricEmbedding η P → IsImageOf P L → Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) L.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p →
  ∃ Φ : AutomorphismFamily (groundField k Ω) L a, ApproxRepresents η P (fun i => a (e i)) p.τ Φ.g.toRingEquiv ∧ Φ.HasGroupLaw
def TorusMapsToTorus : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {N j : ℕ} (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω) (a : Fin N → Ω)
  (K₀ : IntermediateField k K) (χ : Fin j → K) (i₀ : Fin j) (p : LocalPresentation k K) (e : Fin p.N ↪ Fin N)
  (Φ : AutomorphismFamily (groundField k Ω) L a), IsIsometricEmbedding η P → IsImageOf P L → IsGaussTuple (normValuation Ω) L.val a 1 → IsTorusFamily K₀ χ i₀ p →
  ApproxRepresents η P (fun i => a (e i)) p.τ Φ.g.toRingEquiv → Φ.IsTorusAction (overPrimeSubfield (K₀.map P)) (fun i => P (χ i)) i₀
def ImageOfDirectionIsDirection : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω) (σ : LogRegularLocalRing η) (l : σ.CoordinateIndex)
  (α : PowerSeriesHom k K Unit) (cap : ℝ), IsIsometricEmbedding η P → IsImageOf P L → σ.IsCoordinateTranslation l α → 0 < cap → cap < 1 →
  ∃ Ax : Desingularization.LogResolution.StableCharts.CoordinateTranslation L, Ax.cap = cap ∧ IsImageDirection P α Ax.τ ∧ ∀ t, 0 < t → (Ax.IsNormNonincreasingOnDisc t ↔ IsInvariantUnderPolydisc η (fun _ => t) α)
def DirectionExtendsAlongGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (P : K →ₐ[k] Ω) (P' : K' →ₐ[k] Ω)
  (L L' : IntermediateField (PrimeField Ω) Ω) (h : L ≤ L') (u : Fin s → Ω) (α : PowerSeriesHom k K Unit) (α' : PowerSeriesHom k K' Unit)
  (Ax : Desingularization.LogResolution.StableCharts.CoordinateTranslation L), IsImageOf P L → IsImageOf P' L' → (∀ f, P' (i f) = P f) → (∀ b, P' (v b) = u b) →
  IsImageDirection P α Ax.τ → IsExtensionFixing i v α α' → ∃ τ' : L' →ₐ[PrimeField Ω] PowerSeries L', Ax.IsExtensionFixing h u τ' ∧ IsImageDirection P' α' τ'
def EmbeddingExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s : ℕ} (η : SeminormPoint k K) (η' : SeminormPoint k K') (i : K →ₐ[k] K')
  (v : Fin s → K') (c : Fin s → ℝ) (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω) (u : Fin s → Ω), IsIsometricEmbedding η P →
  IsImageOf P L → IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) → IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal) →
  ∃ P' : K' →ₐ[k] Ω, IsIsometricEmbedding η' P' ∧ IsImageOf P' (adjoinTuple L u) ∧ (∀ f, P' (i f) = P f) ∧ ∀ a, P' (v a) = u a
def ChartOverGroundLifts : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω), IsIsometricEmbedding η P → IsImageOf P L →
  ∀ C' : ValuationChart (normValuation Ω) L, C'.IsCenterOfFiniteType (groundField k Ω) → ∃ C : LogRegularLocalRing η, C.IsChart ∧ IsImageChart P C C' ∧
    (∀ f, C'.IsAdaptedMonomial (P f) → C.IsAdaptedMonomial f) ∧ ∀ A : Subalgebra k K, C'.HasMonomialDenominators (imageSubalgebra P A) → C.HasMonomialDenominators A
def RepresentationExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] {s N : ℕ} (η : SeminormPoint k K) (η' : SeminormPoint k K') (i : K →ₐ[k] K') (v : Fin s → K')
  (c : Fin s → ℝ) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (τ' : PowerSeriesHom k K' (Fin p.N)) (P : K →ₐ[k] Ω) (P' : K' →ₐ[k] Ω)
  (L' : IntermediateField (PrimeField Ω) Ω) (a : Fin N → Ω) (e : Fin p.N ↪ Fin N) (g g' : Ω ≃+* Ω),
  IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → IsIsometricEmbedding η P → IsIsometricEmbedding η' P' → IsImageOf P' L' →
  (∀ f, P' (i f) = P f) → IsGaussTuple (normValuation Ω) L'.val a 1 → η.HasCenterOn R₀ → IsFamily η R₀ S p → IsExtensionFixing i v p.τ τ' →
  (∀ z, ‖g' z‖ = ‖z‖) → ApproxRepresents η P (fun j => a (e j)) p.τ g → (∀ f, g' (P f) = g (P f)) →
  (∀ b, g' (P' (v b)) = P' (v b)) → ApproxRepresents η' P' (fun j => a (e j)) τ' g'
def TorusOfVariableIsFamily : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ} (η : SeminormPoint k K)
  (η' : SeminormPoint k K') (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (R₀ S₀ : Subalgebra k K) (b : Fin s)
  (τ' : PowerSeriesHom k K' Unit), IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → η.R = ⊤ → IsLocalSubalgebra R₀ → η.HasCenterOn R₀ →
  MaximalIdealNormBounded η R₀ → IsFractionSubalgebra S₀ → S₀ ≤ R₀ → (∀ f, τ' (i f) = C (i f)) →
  (∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b')) →
  ∃ (τ₁ : PowerSeriesHom k K' (Fin 1)) (hid : ∀ f, constantCoeff (τ₁ f) = f) (hT : τ₁ 1 = C 1) (R₀' : Subalgebra k K'),
    η'.HasCenterOn R₀' ∧ IsFamily η' R₀' (Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v)) ⟨1, τ₁, hid, 1, fun _ => true, hT⟩ ∧
    (∀ R : Subalgebra k K', (Preserves τ₁ R → Preserves τ' R) ∧ ∀ m, IsUnitMultiple R τ₁ m → IsUnitMultiple R τ' m) ∧
    ∀ {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {N : ℕ} (P' : K' →ₐ[k] Ω)
      (L' : IntermediateField (PrimeField Ω) Ω) (a : Fin N → Ω) (l : Fin N) (g : Ω ≃+* Ω), IsIsometricEmbedding η' P' → IsImageOf P' L' →
      IsGaussTuple (normValuation Ω) L'.val a 1 → (∀ f, g (P' (i f)) = P' (i f)) →
      (∀ b', g (P' (v b')) = if b' = b then P' (v b') * (1 + a l) else P' (v b')) → ApproxRepresents η' P' (fun _ => a l) τ₁ g
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
