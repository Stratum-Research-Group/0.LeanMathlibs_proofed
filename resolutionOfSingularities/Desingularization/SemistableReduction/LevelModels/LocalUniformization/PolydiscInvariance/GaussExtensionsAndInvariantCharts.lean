import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def LocalUniformizationAtTorusInvariant (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K)
  (P : List (LocalPresentation vk K)), TorusInvariantSetup K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n → ∀ Ψ : Finset K, 0 ∉ Ψ →
  ∃ C : FramedSemistableRing η, C.IsChart ∧ C.HasMonomialDenominators A ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ

def ExistsChartAfterGaussExtension (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K)
  (P : List (LocalPresentation vk K)), TorusInvariantSetup K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n → IsInvariantUnderEtaleBall η → ∀ Ψ : Finset K, 0 ∉ Ψ →
  ∀ (I : Type) [Finite I] (σ : I → FramedSemistableRing η) (l : ∀ a, (σ a).CoordIndex) (α : I → PowerSeriesHom vk K Unit) (cap g : ℝ),
  (∀ a, (σ a).IsCoordinateTranslation (l a) (α a)) → 0 < cap → cap < 1 → 1 < g →
  ∃ (s : ℕ) (c : Fin s → ℝ) (ℓ : I → Fin s), (∀ b, 0 < c b ∧ c b < 1) ∧
    (∀ a, c (ℓ a) ≤ cap ∧ ∀ t, 0 < t → ¬ IsInvariantUnderPolydisc η (fun _ => t) (α a) → c (ℓ a) < t * g) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint vk K'),
      IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → ∃ C : FramedSemistableRing η', C.IsChart ∧
        C.HasMonomialDenominators (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial (i ψ)) ∧ (∀ b, C.IsAdaptedMonomial (v b)) ∧
        (∀ p ∈ P, ∀ τ' : PowerSeriesHom vk K' (Fin p.N), IsExtensionFixing i v p.τ τ' → C.PreservesCoordinates τ') ∧
        (∀ b (τ' : PowerSeriesHom vk K' Unit), (∀ f, τ' (i f) = MvPowerSeries.C (i f)) →
          (∀ b', τ' (v b') = if b' = b then MvPowerSeries.C (v b') * (1 + X ()) else MvPowerSeries.C (v b')) → C.PreservesCoordinates τ') ∧
        ∀ a (α' : PowerSeriesHom vk K' Unit), IsExtensionFixing i v (α a) α' → C.PreservesCoordinates (rescaleBy (fun _ => v (ℓ a)) α') ∧
          (c (ℓ a) < cap → MovesVisibly C.R (Set.range C.x) (rescaleBy (fun _ => v (ℓ a)) α'))

def ToricRefinement : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : SeminormPoint vk K) (C : FramedSemistableRing η) (Ψ : Finset K), η.R = ⊤ → C.IsChart → (∀ ψ ∈ Ψ, C.IsMonomial ψ) →
  ∃ C' : FramedSemistableRing η, C'.IsChart ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ C'.c = C.c ∧ C.R ≤ C'.R ∧ (∀ f, C.IsMonomial f → C'.IsMonomial f) ∧
    (∀ f, C.IsAdaptedMonomial f → C'.IsAdaptedMonomial f) ∧ (∀ A, C.HasMonomialDenominators A → C'.HasMonomialDenominators A) ∧ ∀ {σ : Type} (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → C.PreservesCoordinates τ → C'.PreservesCoordinates τ

structure SeparableAlgebraicityOfWords : Prop where
  car : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {R S : Subalgebra vk.integer K}, IsLocalSubalgebra R → IsFractionSubalgebra S → IsDeformationMap τ → IsInHenselization R S τ → IsSeparableAlgebraic vk τ
  word : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)), (∀ p ∈ l, IsSeparableAlgebraic vk p.τ) → IsSeparableAlgebraic vk (expansionOfList l).τ
  car_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : K → MvPowerSeries σ K) {R R' S : Subalgebra vk.integer K}, Dominates R' R → IsInHenselization R S τ → IsInHenselization R' S τ
  car_ext : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {σ ι : Type} [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (τ : PowerSeriesHom vk K σ)
    (τ' : PowerSeriesHom vk K' σ) {R S : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}, IsExtensionFixing i v τ τ' → IsLocalSubalgebra R' → Dominates R' (R.map (i.restrictScalars vk.integer)) →
    (∀ a, v a ∈ R') → IsInHenselization R S τ → IsPurelyTranscendentalBy i v → IsInHenselization R' (Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) τ'
  ofAlg : ∀ {K : Type u} [Field K] [Algebra k K] (p : LocalPresentation vk K) (A R : Subalgebra vk.integer K), GlobalPrincipalization.IsAffineChart A → p.IsAlgebraicOn A → R ∈ spec A → p.T ∈ nonunitsIn R →
    ∃ S, A ≤ S ∧ IsInHenselization R S p.τ

def InvariantFieldSeparatingBasis : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (P : List (LocalPresentation vk K)) (η : SeminormPoint vk K), η.R = ⊤ → Algebra.EssFiniteType k K →
  ∃ (m e : ℕ) (q : Fin m → K) (v : Fin e → K), IsSeparablyGenerated vk (Sum.elim q v) ∧ Algebra.trdeg k K = (m + e : ℕ) ∧
    (∀ p ∈ P, ∀ a, p.τ (q a) = C (q a)) ∧ (∀ a, η.v (q a) ≤ 1) ∧ (∀ a, η.v (v a) ≤ 1) ∧
    ∃ l : List (LocalPresentation vk K), (∀ p ∈ l, p ∈ P) ∧ AlgebraicIndependent K fun a => (expansionOfList l).τ (v a)

def TranslationBallInvariantUnderSmallPolydisc : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (η : SeminormPoint vk K) (ω : PowerSeriesHom vk K σ) (m e : ℕ) (q : Fin m → K) (v : Fin e → K)
  (B : PowerSeriesHom vk K (Fin m ⊕ Fin e)), η.R = ⊤ → IsDeformationMap ω → IsInvariantUnderUnitPolydisc η ω → IsSeparableAlgebraic vk ω → (∀ a, ω (q a) = C (q a)) →
  AlgebraicIndependent K (fun a => ω (v a)) → IsTranslationBall vk B (Sum.elim q v) (fun _ => false) →
  ∃ r, 0 < r ∧ IsInvariantUnderPolydisc η (Sum.elim (fun _ => 0) fun _ => r) B

def ExistsBallAndStandardEtale : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool), IsSeparablyGenerated vk x →
  Algebra.trdeg k K = (Fintype.card σ : ℕ) → (∀ i, ε i = true → x i ≠ 0) → (∃ q : PowerSeriesHom vk K σ, IsTranslationBall vk q x ε) ∧
  ∀ A : Subalgebra vk.integer K, A.FG → IsFractionSubalgebra A → (∀ i, x i ∈ A) → ∃ (A' : Subalgebra vk.integer K) (h : K), A ≤ A' ∧ A'.FG ∧
    (∀ f ∈ A', IsIntegral A f) ∧ IsStandardEtale (Set.range x) x A' h

def ScaledBallCarried : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (q : PowerSeriesHom vk K σ) (S : Set K) (x : σ → K) (ε : σ → Bool) (A : Subalgebra vk.integer K) (h : K),
  IsTranslationBall vk q x ε → MapsFieldOfDefinitionToPowerSeries vk q → A.FG → (∀ f ∈ S, f ∈ A) →
  (∀ f ∈ S, ∃ P₁ ∈ polynomialSubalgebra (Algebra.adjoin vk.integer S) σ, ∃ P₂ ∈ polynomialSubalgebra (Algebra.adjoin vk.integer S) σ, constantCoeff P₂ = 1 ∧ P₂ * q f = P₁) →
  IsStandardEtale S x A h → ∃ N₀ : ℕ, ∀ N ≥ N₀, MapsCoeffsInto (rescaleBy (fun _ => h ^ N) q) A ∧
  ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : K') (R' : Subalgebra vk.integer K'), IsPurelyTranscendentalBy i ![v] → IsLocalSubalgebra R' →
    let S := Algebra.adjoin vk.integer (i '' (A : Set K) ∪ {v / i h ^ N});
    S ≤ R' → v / i h ^ N ∈ nonunitsIn R' → (∃ ψ : PowerSeriesHom vk K' σ, IsScaledExtension i v q ψ) ∧ ∀ ψ : PowerSeriesHom vk K' σ, IsScaledExtension i v q ψ →
      IsInHenselization R' S ψ ∧ (∀ f ∈ S, ∀ d, d ≠ 0 → coeff d (ψ f) / (v / i h ^ N) ∈ S) ∧ ScalesByUnit S ψ (v / i h ^ N) ∧
      ∀ f ∈ A, f ≠ 0 → h / f ∈ A → ScalesByUnit S ψ (i f)

def ExistsPushedValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (q : PowerSeriesHom vk K σ) (x : σ → K) (ε : σ → Bool) (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K)
  (h : K), IsTranslationBall vk q x ε → η.R = ⊤ → IsFractionSubalgebra A → R₀ ∈ spec A → η.HasCenter R₀ → h ∈ A → MapsCoeffsInto (rescaleBy (fun _ => h) q) A →
  ∀ m : ℝ, 0 < m → m < η.v h ^ 2 → ∃ η₁, IsGaussPointOfBall η q A m η₁ ∧ η₁.HasCenter R₀ ∧ IsInvariantUnderPolydisc η₁ (fun _ => m) q ∧
    (∀ f, f ≠ 0 → IsInvariantUnderPolydisc η (fun _ => m) q → η₁.v f = η.v f) ∧
    ∀ f ∈ A, f ≠ 0 → h / f ∈ A → η₁.v f = η.v f

def PushedValuationInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (η : SeminormPoint vk K) (τ : PowerSeriesHom vk K σ) (m e : ℕ) (q : Fin m → K) (v : Fin e → K)
  (B : PowerSeriesHom vk K (Fin m ⊕ Fin e)) (A S : Subalgebra vk.integer K) (h : K) (r : ℝ), η.R = ⊤ → IsDeformationMap τ → IsInvariantUnderUnitPolydisc η τ →
  (∀ a, τ (q a) = C (q a)) → IsTranslationBall vk B (Sum.elim q v) (fun _ => false) → 0 < r →
  IsInvariantUnderPolydisc η (Sum.elim (fun _ => 0) fun _ => r) B → A.FG → IsFractionSubalgebra A → h ≠ 0 → MapsCoeffsInto (rescaleBy (fun _ => h) B) A →
  (∀ f ∈ A, η.v f ≤ 1) → IsFractionSubalgebra S → MapsCoeffsInto τ S → (∀ f ∈ S, ∃ a ∈ A, ∃ b ∈ A, η.v b = 1 ∧ f = a / b) →
  ∃ m₀, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ → ∀ η₁, IsGaussPointOfBall η B A m' η₁ → IsInvariantUnderUnitPolydisc η₁ τ

structure GaussExtensionProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ)
    (η : SeminormPoint vk K), IsPurelyTranscendentalBy i v → IsFractionSubalgebra η.R → (∀ a, 0 < c a) → ∃! η', IsGaussExtension i v c η η'
  top : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}, IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) → (η'.R = ⊤ ↔ η.R = ⊤) ∧ ∀ a, IsUnitIn η'.R (v a)
  invariantWithRadius_iff : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} (τ : PowerSeriesHom vk K σ) (τ' : PowerSeriesHom vk K' σ) {ρ : σ → ℝ}, IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' →
    (∀ a, 0 ≤ c a) → (∀ s, 0 ≤ ρ s) → IsDeformationMap τ → IsExtensionFixing i v τ τ' → (IsInvariantUnderPolydisc η' ρ τ' ↔ IsInvariantUnderPolydisc η ρ τ)
  tor : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} (τ' : PowerSeriesHom vk K' σ), IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 ≤ c a) →
    (∀ f, τ' (i f) = C (i f)) → (∀ a, ScalesByUnit (⊥ : Subalgebra vk.integer K') τ' (v a)) → IsInvariantUnderUnitPolydisc η' τ'
  ofTor : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Fintype ι] [DecidableEq ι] {i : K →ₐ[k] K'} {v : ι → K'}
    {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} (τ' : PowerSeriesHom vk K' ι) (S : Subalgebra vk.integer K), IsPurelyTranscendentalBy i v → IsRestriction i η' η → IsLocalizationOf S η.R →
    IsLocalizationOf (Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) η'.R →
    (∀ f, τ' (i f) = C (i f)) → (∀ a, τ' (v a) = C (v a) * (1 + X a)) → IsInvariantUnderUnitPolydisc η' τ' → IsGaussExtension i v (fun a => η'.v (v a)) η η'
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {K' K'' : Type u} [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] {ι ι' ι'' : Type} {i : K →ₐ[k] K'}
    {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''} {v'' : ι'' → K''} {c'' : ι'' → ℝ} (e : ι ⊕ ι' ≃ ι'')
    {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} {η'' : SeminormPoint vk K''}, IsPurelyTranscendentalBy i v → IsPurelyTranscendentalBy i' v' → (∀ a, v'' (e (.inl a)) = i' (v a)) →
    (∀ a, v'' (e (.inr a)) = v' a) → (∀ a, 0 < c'' a) → IsPurelyTranscendentalBy (i'.comp i) v'' ∧
    (IsGaussExtension i v (fun a => c'' (e (.inl a))) η η' →
      (IsGaussExtension i' v' (fun a => c'' (e (.inr a))) η' η'' ↔ IsGaussExtension (i'.comp i) v'' c'' η η''))
  extM : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'}, IsPurelyTranscendentalBy i v →
    (∀ {σ : Type} (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → ∃ τ' : PowerSeriesHom vk K' σ, IsDeformationMap τ' ∧ IsExtensionFixing i v τ τ') ∧
    ∀ p : LocalPresentation vk K, ∃ p' : LocalPresentation vk K', ExtendsPresentationFixingVars i v p p' ∧ (p.HasGroupLaw → p'.HasGroupLaw)

def TorusSplitsByWeights : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (tor : LocalPresentation vk K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor →
  ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation vk K), IsPurelyTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧
    (∀ a, IsTorusPresentation (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).HasGroupLaw ∧ (t a).T = 1 ∧
      (∀ η : SeminormPoint vk K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
      (∀ S R : Subalgebra vk.integer K, G.IsHomogeneousSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsInHenselization R S (t a).τ) ∧
      ∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f → ScalesByUnit (⊥ : Subalgebra vk.integer K) (t a).τ f) ∧
    ∀ R : Subalgebra vk.integer K, (∀ a, MapsCoeffsInto (t a).τ R) → MapsCoeffsInto tor.τ R ∧
      (∀ I : Set K, (∀ a, MapsCoeffsInto (t a).τ (span R I)) → MapsCoeffsInto tor.τ (span R I)) ∧
      ∀ x, (∀ a, ScalesByUnit R (t a).τ x) → ScalesByUnit R tor.τ x
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
