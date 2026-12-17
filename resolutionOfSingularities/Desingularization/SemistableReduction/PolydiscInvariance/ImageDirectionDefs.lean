import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]
def IsImageDirection (P : K →ₐ[k] Ω) {L : IntermediateField k Ω} (α : SeriesAlgHom k K Unit) (Ax : CoordinateTranslation L) : Prop :=
  ∀ (f : K) (z : L), (z : Ω) = P f → ∀ n : ℕ, ((PowerSeries.coeff n (Ax.τ z) : L) : Ω) = P (coeff (Finsupp.single () n) (α f))
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def MinimalCenteredSubalgebraOfTorusInvariantData : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K) (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P →
  Algebra.EssFiniteType k K ∧ IsLocalSubalgebra R₀ ∧ MaximalIdealNormBounded η R₀ ∧ A ≤ R₀ ∧ (∀ f ∈ A, η.v f ≤ 1) ∧
  ∀ R : Subalgebra k K, η.HasCenter R → A ≤ R → R₀ ≤ R

def FamilyExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K')
  (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (τ' : SeriesAlgHom k K' (Fin p.N)),
  IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → η.R = ⊤ → IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ →
  IsFamilyAt η R₀ S p → ExtendsFixing i v p.τ τ' →
  ∃ (hid : ∀ f, constantCoeff (τ' f) = f) (hT : τ' (i p.T) = C (i p.T)) (R₀' : Subalgebra k K'),
    IsLocalSubalgebra R₀' ∧ η'.HasCenter R₀' ∧ MaximalIdealNormBounded η' R₀' ∧
    IsFamilyAt η' R₀' (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) ⟨p.N, τ', hid, i p.T, p.ε, hT⟩ ∧
    i '' (R₀ : Set K) ⊆ R₀' ∧ (∀ a, v a ∈ R₀') ∧
    ∀ R : Subalgebra k K', η'.HasCenter R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R

def VariableTorusIsFamily : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K')
  (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (R₀ S₀ : Subalgebra k K) (b : Fin s) (τ' : SeriesAlgHom k K' Unit),
  IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → η.R = ⊤ → IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ →
  SpansFractionField S₀ → S₀ ≤ R₀ →
  (∀ f, τ' (i f) = C (i f)) → (∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b')) →
  ∃ (τ₁ : SeriesAlgHom k K' (Fin 1)) (hid : ∀ f, constantCoeff (τ₁ f) = f) (hT : τ₁ 1 = C 1) (R₀' : Subalgebra k K'),
    (∀ f (d : Fin 1 →₀ ℕ), coeff d (τ₁ f) = coeff (Finsupp.equivMapDomain finOneEquiv d) (τ' f)) ∧
    IsLocalSubalgebra R₀' ∧ η'.HasCenter R₀' ∧ MaximalIdealNormBounded η' R₀' ∧ IsFamilyAt η' R₀' (Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v)) ⟨1, τ₁, hid, 1, fun _ => true, hT⟩ ∧
    i '' (R₀ : Set K) ⊆ R₀' ∧ (∀ a, v a ∈ R₀') ∧
    (∀ R : Subalgebra k K', η'.HasCenter R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R) ∧
    (∀ R : Subalgebra k K', (PreservesCoeffs τ₁ R ↔ PreservesCoeffs τ' R) ∧ ∀ m, MapsToUnitMultiple R τ₁ m ↔ MapsToUnitMultiple R τ' m) ∧
    ∀ {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (P' : K' →ₐ[k] Ω)
      (L' : IntermediateField k Ω) (a : Fin N → Ω) (l : Fin N) (g : Ω ≃ₐ[k] Ω), IsIsometricEmbedding η' P' → IsImageField P' L' →
      IsGaussTuple (normValuation Ω) L'.val a 1 → (∀ f, g (P' (i f)) = P' (i f)) →
      (∀ b', g (P' (v b')) = if b' = b then P' (v b') * (1 + a l) else P' (v b')) → Represents η' P' (fun _ => a l) τ₁ g

def RepresentationExtends : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s N : ℕ} (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K') (i : K →ₐ[k] K')
  (v : Fin s → K') (c : Fin s → ℝ) (R₀ S : Subalgebra k K) (p : LocalPresentation k K) (τ' : SeriesAlgHom k K' (Fin p.N)) (P : K →ₐ[k] Ω)
  (P' : K' →ₐ[k] Ω) (L L' : IntermediateField k Ω) (a : Fin N → Ω) (e : Fin p.N ↪ Fin N) (g g' : Ω ≃ₐ[k] Ω),
  IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → IsIsometricEmbedding η P → IsImageField P L → IsIsometricEmbedding η' P' → IsImageField P' L' →
  (∀ f, P' (i f) = P f) → ValuedFunctionFieldsEmbedIsometrically k Ω → LargeField k Ω → IsGaussTuple (normValuation Ω) L'.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → MaximalIdealNormBounded η R₀ →
  IsFamilyAt η R₀ S p → ExtendsFixing i v p.τ τ' → Represents η P (fun j => a (e j)) p.τ g → (∀ f, g' (P f) = g (P f)) →
  (∀ b, g' (P' (v b)) = P' (v b)) → Represents η' P' (fun j => a (e j)) τ' g'

def ExistsImageDirectionWithSameRadii : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (σ : LogCoordinateSystem η) (l : σ.CoordinateIndex)
  (α : SeriesAlgHom k K Unit) (cap : ℝ), IsIsometricEmbedding η P → IsImageField P L → σ.IsCoordinateTranslation l α → 0 < cap → cap < 1 →
  ∃ Ax : CoordinateTranslation L, Ax.cap = cap ∧ IsImageDirection P α Ax ∧ ∀ t, 0 < t → (Ax.IsNormNonincreasing t ↔ IsInvariantUnderPolydisc η (fun _ => t) α)

def ImageDirectionExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (P : K →ₐ[k] Ω)
  (P' : K' →ₐ[k] Ω) (L L' : IntermediateField k Ω) (h : L ≤ L') (u : Fin s → Ω) (α : SeriesAlgHom k K Unit) (α' : SeriesAlgHom k K' Unit)
  (Ax : CoordinateTranslation L), IsImageField P L → IsImageField P' L' → IsPureTranscendentalExtension i v → (∀ f, P' (i f) = P f) → (∀ b, P' (v b) = u b) →
  IsImageDirection P α Ax → ExtendsFixing i v α α' →
  ∃ τ' : L' →ₐ[k] PowerSeries L', Ax.IsExtension h u τ' ∧
    ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ n : ℕ, ((PowerSeries.coeff n (τ' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f))

end Desingularization.SemistableReduction.CubeTranslations
