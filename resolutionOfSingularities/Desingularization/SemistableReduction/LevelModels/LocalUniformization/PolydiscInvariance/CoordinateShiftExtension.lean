import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DistinguishedCoordinateChart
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

def IsImageCoordinateShift (P : K →ₐ[k] Ω) {L : IntermediateField k Ω} (α : PowerSeriesHom vk K Unit) (Ax : Desingularization.SemistableReduction.LevelSubrings.CoordinateShift L) : Prop :=
  ∀ (f : K) (z : L), (z : Ω) = P f → ∀ n : ℕ, ((PowerSeries.coeff n (Ax.τ z) : L) : Ω) = P (coeff (Finsupp.single () n) (α f))

def IsLocalRingOfFiniteTypeModel (R : Subalgebra vk.integer K) : Prop := ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ R ∈ spec A
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def SetupProperties : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)), TorusInvariantSetup K₀ χ η A R₀ P →
  Algebra.EssFiniteType k K ∧ IsLocalSubalgebra R₀ ∧ NonunitsBoundedAwayFromOne η R₀ ∧ A ≤ R₀ ∧ (∀ f ∈ A, η.v f ≤ 1) ∧
  ∀ R : Subalgebra vk.integer K, η.HasCenter R → A ≤ R → R₀ ≤ R

def FamilyExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ} (η : SeminormPoint vk K) (η' : SeminormPoint vk K')
  (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (R₀ S : Subalgebra vk.integer K) (p : LocalPresentation vk K) (τ' : PowerSeriesHom vk K' (Fin p.N)),
  IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → η.R = ⊤ → IsLocalSubalgebra R₀ → IsLocalRingOfFiniteTypeModel R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ →
  IsFamilyAt η R₀ S p → IsExtensionFixing i v p.τ τ' →
  ∃ (hid : ∀ f, constantCoeff (τ' f) = f) (hT : τ' (i p.T) = C (i p.T)) (hL : MapsFieldOfDefinitionToPowerSeries vk τ') (R₀' : Subalgebra vk.integer K'),
    IsLocalSubalgebra R₀' ∧ η'.HasCenter R₀' ∧ NonunitsBoundedAwayFromOne η' R₀' ∧ IsLocalRingOfFiniteTypeModel R₀' ∧
    IsFamilyAt η' R₀' (Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) ⟨p.N, τ', hid, i p.T, p.ε, hT, hL⟩ ∧
    i '' (R₀ : Set K) ⊆ R₀' ∧ (∀ a, v a ∈ R₀') ∧
    ∀ R : Subalgebra vk.integer K', η'.HasCenter R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R

def VariableTorusIsFamily : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ} (η : SeminormPoint vk K) (η' : SeminormPoint vk K')
  (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (R₀ S₀ : Subalgebra vk.integer K) (b : Fin s) (τ' : PowerSeriesHom vk K' Unit),
  IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → η.R = ⊤ → IsLocalSubalgebra R₀ → IsLocalRingOfFiniteTypeModel R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ →
  IsFractionSubalgebra S₀ → S₀ ≤ R₀ → (∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) →
  (∀ f, τ' (i f) = C (i f)) → (∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b')) →
  ∃ (τ₁ : PowerSeriesHom vk K' (Fin 1)) (hid : ∀ f, constantCoeff (τ₁ f) = f) (hT : τ₁ 1 = C 1) (hL : MapsFieldOfDefinitionToPowerSeries vk τ₁) (R₀' : Subalgebra vk.integer K'),
    (∀ f (d : Fin 1 →₀ ℕ), coeff d (τ₁ f) = coeff (Finsupp.equivMapDomain finOneEquiv d) (τ' f)) ∧
    IsLocalSubalgebra R₀' ∧ η'.HasCenter R₀' ∧ NonunitsBoundedAwayFromOne η' R₀' ∧ IsLocalRingOfFiniteTypeModel R₀' ∧ IsFamilyAt η' R₀' (Algebra.adjoin vk.integer (i '' (S₀ : Set K) ∪ Set.range v)) ⟨1, τ₁, hid, 1, fun _ => true, hT, hL⟩ ∧
    i '' (R₀ : Set K) ⊆ R₀' ∧ (∀ a, v a ∈ R₀') ∧
    (∀ R : Subalgebra vk.integer K', η'.HasCenter R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R) ∧
    (∀ R : Subalgebra vk.integer K', (MapsCoeffsInto τ₁ R ↔ MapsCoeffsInto τ' R) ∧ ∀ m, ScalesByUnit R τ₁ m ↔ ScalesByUnit R τ' m) ∧
    ∀ {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ} (P' : K' →ₐ[k] Ω)
      (L' : IntermediateField k Ω) (a : Fin N → Ω) (l : Fin N) (g : Ω ≃ₐ[k] Ω), IsIsometricEmbedding η' P' → IsImageField P' L' →
      IsGaussTuple (normValuation Ω) L'.val a 1 → (∀ f, g (P' (i f)) = P' (i f)) →
      (∀ b', g (P' (v b')) = if b' = b then P' (v b') * (1 + a l) else P' (v b')) → Represents η' P' (fun _ => a l) τ₁ g

def RepresentsExtendedFamily : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s N : ℕ} (η : SeminormPoint vk K) (η' : SeminormPoint vk K') (i : K →ₐ[k] K')
  (v : Fin s → K') (c : Fin s → ℝ) (R₀ S : Subalgebra vk.integer K) (p : LocalPresentation vk K) (τ' : PowerSeriesHom vk K' (Fin p.N)) (P : K →ₐ[k] Ω)
  (P' : K' →ₐ[k] Ω) (L L' : IntermediateField k Ω) (a : Fin N → Ω) (e : Fin p.N ↪ Fin N) (g g' : Ω ≃ₐ[k] Ω),
  IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a ∧ c a ≤ 1) → IsIsometricEmbedding η P → IsImageField P L → IsIsometricEmbedding η' P' → IsImageField P' L' →
  (∀ f, P' (i f) = P f) → EmbedsValuedFunctionFields vk Ω → IsLargeExtension k Ω → IsGaussTuple (normValuation Ω) L'.val a 1 → IsLocalSubalgebra R₀ → η.HasCenter R₀ → NonunitsBoundedAwayFromOne η R₀ →
  IsFamilyAt η R₀ S p → IsExtensionFixing i v p.τ τ' → Represents η P (fun j => a (e j)) p.τ g → (∀ f, g' (P f) = g (P f)) →
  (∀ b, g' (P' (v b)) = P' (v b)) → Represents η' P' (fun j => a (e j)) τ' g'

def ExistsCoordinateShiftOfRegularDirection : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] [IsAlgClosed Ω] (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (σ : FramedSemistableRing η) (l : σ.CoordIndex)
  (α : PowerSeriesHom vk K Unit) (cap : ℝ), IsIsometricEmbedding η P → IsImageField P L →
  σ.IsCoordinateTranslation l α → 0 < cap → cap < 1 →
  ∃ Ax : Desingularization.SemistableReduction.LevelSubrings.CoordinateShift L, Ax.cap = cap ∧ IsImageCoordinateShift P α Ax ∧ ∀ t, 0 < t → (Ax.FixesAtRadius t ↔ IsInvariantUnderPolydisc η (fun _ => t) α)

def CoordinateShiftExtendsToGaussExtension : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (P : K →ₐ[k] Ω)
  (P' : K' →ₐ[k] Ω) (L L' : IntermediateField k Ω) (h : L ≤ L') (u : Fin s → Ω) (α : PowerSeriesHom vk K Unit) (α' : PowerSeriesHom vk K' Unit)
  (Ax : Desingularization.SemistableReduction.LevelSubrings.CoordinateShift L), IsImageField P L → IsImageField P' L' → IsPurelyTranscendentalBy i v → (∀ f, P' (i f) = P f) → (∀ b, P' (v b) = u b) →
  IsImageCoordinateShift P α Ax → IsExtensionFixing i v α α' →
  ∃ τ' : L' →ₐ[k] PowerSeries L', Ax.IsExtension h u τ' ∧
    ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ n : ℕ, ((PowerSeries.coeff n (τ' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
