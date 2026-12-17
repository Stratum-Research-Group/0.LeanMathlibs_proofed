import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

def ChartsSeeingFunctionsExist (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K)
  (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n → ∀ Ψ : Finset K, 0 ∉ Ψ →
  ∃ C : LogCoordinateSystem η, C.IsChart ∧ C.HasMonomialDenominators A ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ

def VisibleCoordinateChartsOnGaussExtension (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K)
  (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n → IsInvariantUnderBall η → ∀ Ψ : Finset K, 0 ∉ Ψ →
  ∀ (I : Type) [Finite I] (σ : I → LogCoordinateSystem η) (l : ∀ a, (σ a).CoordinateIndex) (α : I → SeriesAlgHom k K Unit) (cap g : ℝ),
  (∀ a, (σ a).IsCoordinateTranslation (l a) (α a)) → 0 < cap → cap < 1 → 1 < g →
  ∃ (s : ℕ) (c : Fin s → ℝ) (ℓ : I → Fin s), (∀ b, 0 < c b ∧ c b < 1) ∧
    (∀ a, c (ℓ a) ≤ cap ∧ ∀ t, 0 < t → ¬ IsInvariantUnderPolydisc η (fun _ => t) (α a) → c (ℓ a) < t * g) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : Desingularization.LogRegularModels.SeminormPoint k K'),
      IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → ∃ C : LogCoordinateSystem η', C.IsChart ∧
        C.HasMonomialDenominators (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial (i ψ)) ∧ (∀ b, C.IsAdaptedMonomial (v b)) ∧
        (∀ p ∈ P, ∀ τ' : SeriesAlgHom k K' (Fin p.N), ExtendsFixing i v p.τ τ' → C.PreservesChart τ') ∧
        (∀ b (τ' : SeriesAlgHom k K' Unit), (∀ f, τ' (i f) = MvPowerSeries.C (i f)) →
          (∀ b', τ' (v b') = if b' = b then MvPowerSeries.C (v b') * (1 + X ()) else MvPowerSeries.C (v b')) → C.PreservesChart τ') ∧
        ∀ a (α' : SeriesAlgHom k K' Unit), ExtendsFixing i v (α a) α' → C.PreservesChart (rescaleSeries (fun _ => v (ℓ a)) α') ∧
          (c (ℓ a) < cap → MovesVisibly C.R (Set.range C.x) (rescaleSeries (fun _ => v (ℓ a)) α'))

def ToricRefinementExists : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : Desingularization.LogRegularModels.SeminormPoint k K) (C : LogCoordinateSystem η) (Ψ : Finset K), η.R = ⊤ → C.IsChart → (∀ ψ ∈ Ψ, C.IsMonomial ψ) →
  ∃ C' : LogCoordinateSystem η, C'.IsChart ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ C'.c = C.c ∧ C.R ≤ C'.R ∧ (∀ f, C.IsMonomial f → C'.IsMonomial f) ∧
    (∀ f, C.IsAdaptedMonomial f → C'.IsAdaptedMonomial f) ∧ (∀ A, C.HasMonomialDenominators A → C'.HasMonomialDenominators A) ∧ ∀ {σ : Type} (τ : SeriesAlgHom k K σ), IsDeformation τ → C.PreservesChart τ → C'.PreservesChart τ

structure CarriedDeformationsSeparablyAlgebraic : Prop where
  car : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R S : Subalgebra k K}, IsLocalSubalgebra R → SpansFractionField S → IsDeformation τ → InHenselization R S τ → IsSeparableAlgebraic k τ
  word : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)), (∀ p ∈ l, IsSeparableAlgebraic k p.τ) → IsSeparableAlgebraic k (composeList l).τ
  car_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : K → MvPowerSeries σ K) {R R' S : Subalgebra k K}, Desingularization.LogRegularModels.Dominates R' R → InHenselization R S τ → InHenselization R' S τ
  car_ext : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K') (τ : SeriesAlgHom k K σ)
    (τ' : SeriesAlgHom k K' σ) {R S : Subalgebra k K} {R' : Subalgebra k K'}, ExtendsFixing i v τ τ' → IsLocalSubalgebra R' → Desingularization.LogRegularModels.Dominates R' (R.map i) →
    (∀ a, v a ∈ R') → InHenselization R S τ → InHenselization R' (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) τ'
  ofAlg : ∀ {K : Type u} [Field K] [Algebra k K] (p : LocalPresentation k K) (A R : Subalgebra k K), Desingularization.LogRegularModels.IsAffineChart A → p.IsAlgebraicOn A → R ∈ Desingularization.LogRegularModels.spec A → p.T ∈ Desingularization.LogRegularModels.nonUnits R →
    ∃ S, A ≤ S ∧ InHenselization R S p.τ

def ExistsSeparatingInvariantCoordinates : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (P : List (LocalPresentation k K)) (η : Desingularization.LogRegularModels.SeminormPoint k K), η.R = ⊤ → Algebra.EssFiniteType k K →
  ∃ (m e : ℕ) (q : Fin m → K) (v : Fin e → K), IsSeparablyGenerated k (Sum.elim q v) ∧ Algebra.trdeg k K = (m + e : ℕ) ∧
    (∀ p ∈ P, ∀ a, p.τ (q a) = C (q a)) ∧ (∀ a, η.v (q a) ≤ 1) ∧ (∀ a, η.v (v a) ≤ 1) ∧
    ∃ l : List (LocalPresentation k K), (∀ p ∈ l, p ∈ P) ∧ AlgebraicIndependent K fun a => (composeList l).τ (v a)

def SmallFiberBallsInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (η : Desingularization.LogRegularModels.SeminormPoint k K) (ω : SeriesAlgHom k K σ) (m e : ℕ) (q : Fin m → K) (v : Fin e → K)
  (B : SeriesAlgHom k K (Fin m ⊕ Fin e)), η.R = ⊤ → IsDeformation ω → IsInvariantUnderUnitPolydisc η ω → IsSeparableAlgebraic k ω → (∀ a, ω (q a) = C (q a)) →
  AlgebraicIndependent K (fun a => ω (v a)) → IsCoordinateBall k B (Sum.elim q v) (fun _ => false) →
  ∃ r, 0 < r ∧ IsInvariantUnderPolydisc η (Sum.elim (fun _ => 0) fun _ => r) B

def BallsAndStandardEtaleFormsExist : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool), IsSeparablyGenerated k x →
  Algebra.trdeg k K = (Fintype.card σ : ℕ) → (∀ i, ε i = true → x i ≠ 0) → (∃ q : SeriesAlgHom k K σ, IsCoordinateBall k q x ε) ∧
  ∀ A : Subalgebra k K, A.FG → SpansFractionField A → (∀ i, x i ∈ A) → ∃ (A' : Subalgebra k K) (h : K), A ≤ A' ∧ A'.FG ∧
    (∀ f ∈ A', IsIntegral A f) ∧ IsStandardEtale x A' h

def ScaledBallCarried : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (q : SeriesAlgHom k K σ) (x : σ → K) (ε : σ → Bool) (A : Subalgebra k K) (h : K),
  IsCoordinateBall k q x ε → A.FG → IsStandardEtale x A h → ∃ N₀ : ℕ, ∀ N ≥ N₀, PreservesCoeffs (rescaleSeries (fun _ => h ^ N) q) A ∧
  ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : K') (R' : Subalgebra k K'), IsPureTranscendentalExtension i ![v] → IsLocalSubalgebra R' →
    let S := Algebra.adjoin k (i '' (A : Set K) ∪ {v / i h ^ N});
    S ≤ R' → v / i h ^ N ∈ Desingularization.LogRegularModels.nonUnits R' → (∃ ψ : SeriesAlgHom k K' σ, IsScaledExtension i v q ψ) ∧ ∀ ψ : SeriesAlgHom k K' σ, IsScaledExtension i v q ψ →
      InHenselization R' S ψ ∧ (∀ f ∈ S, ∀ d, d ≠ 0 → coeff d (ψ f) / (v / i h ^ N) ∈ S) ∧ MapsToUnitMultiple S ψ (v / i h ^ N) ∧
      ∀ f ∈ A, f ≠ 0 → h / f ∈ A → MapsToUnitMultiple S ψ (i f)

def PushedGaussPointExists : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (q : SeriesAlgHom k K σ) (x : σ → K) (ε : σ → Bool) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K)
  (h : K), IsCoordinateBall k q x ε → η.R = ⊤ → SpansFractionField A → R₀ ∈ Desingularization.LogRegularModels.spec A → η.HasCenter R₀ → h ∈ A → PreservesCoeffs (rescaleSeries (fun _ => h) q) A →
  ∀ m : ℝ, 0 < m → m < η.v h ^ 2 → ∃ η₁, IsGaussPointOfBall η q A m η₁ ∧ η₁.HasCenter R₀ ∧ IsInvariantUnderPolydisc η₁ (fun _ => m) q ∧
    (∀ f, f ≠ 0 → IsInvariantUnderPolydisc η (fun _ => m) q → η₁.v f = η.v f) ∧
    ∀ f ∈ A, f ≠ 0 → h / f ∈ A → η₁.v f = η.v f

def FamiliesPreservePushedValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (η : Desingularization.LogRegularModels.SeminormPoint k K) (τ : SeriesAlgHom k K σ) (m e : ℕ) (q : Fin m → K) (v : Fin e → K)
  (B : SeriesAlgHom k K (Fin m ⊕ Fin e)) (A S : Subalgebra k K) (h : K) (r : ℝ), η.R = ⊤ → IsDeformation τ → IsInvariantUnderUnitPolydisc η τ →
  (∀ a, τ (q a) = C (q a)) → IsCoordinateBall k B (Sum.elim q v) (fun _ => false) → 0 < r →
  IsInvariantUnderPolydisc η (Sum.elim (fun _ => 0) fun _ => r) B → A.FG → SpansFractionField A → h ≠ 0 → PreservesCoeffs (rescaleSeries (fun _ => h) B) A →
  (∀ f ∈ A, η.v f ≤ 1) → SpansFractionField S → PreservesCoeffs τ S → (∀ f ∈ S, ∃ a ∈ A, ∃ b ∈ A, η.v b = 1 ∧ f = a / b) →
  ∃ m₀, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ → ∀ η₁, IsGaussPointOfBall η B A m' η₁ → IsInvariantUnderUnitPolydisc η₁ τ

structure GaussExtensionProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ)
    (η : Desingularization.LogRegularModels.SeminormPoint k K), IsPureTranscendentalExtension i v → SpansFractionField η.R → (∀ a, 0 < c a) → ∃! η', IsGaussExtension i v c η η'
  top : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'}, IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) → (η'.R = ⊤ ↔ η.R = ⊤) ∧ ∀ a, Desingularization.LogRegularModels.IsUnitIn η'.R (v a)
  invariantRadius_iff : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (τ : SeriesAlgHom k K σ) (τ' : SeriesAlgHom k K' σ) {ρ : σ → ℝ}, IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' →
    (∀ a, 0 ≤ c a) → (∀ s, 0 ≤ ρ s) → IsDeformation τ → ExtendsFixing i v τ τ' → (IsInvariantUnderPolydisc η' ρ τ' ↔ IsInvariantUnderPolydisc η ρ τ)
  tor : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (τ' : SeriesAlgHom k K' σ), IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → (∀ a, 0 ≤ c a) →
    (∀ f, τ' (i f) = C (i f)) → (∀ a, MapsToUnitMultiple (⊥ : Subalgebra k K') τ' (v a)) → IsInvariantUnderUnitPolydisc η' τ'
  ofTor : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Fintype ι] [DecidableEq ι] {i : K →ₐ[k] K'} {v : ι → K'}
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (τ' : SeriesAlgHom k K' ι) (S : Subalgebra k K), IsPureTranscendentalExtension i v → IsRestriction i η' η → IsLocalizationOf S η.R →
    IsLocalizationOf (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) η'.R →
    (∀ f, τ' (i f) = C (i f)) → (∀ a, τ' (v a) = C (v a) * (1 + X a)) → IsInvariantUnderUnitPolydisc η' τ' → IsGaussExtension i v (fun a => η'.v (v a)) η η'
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {K' K'' : Type u} [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] {ι ι' ι'' : Type} {i : K →ₐ[k] K'}
    {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''} {v'' : ι'' → K''} {c'' : ι'' → ℝ} (e : ι ⊕ ι' ≃ ι'')
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} {η'' : Desingularization.LogRegularModels.SeminormPoint k K''}, IsPureTranscendentalExtension i v → IsPureTranscendentalExtension i' v' → (∀ a, v'' (e (.inl a)) = i' (v a)) →
    (∀ a, v'' (e (.inr a)) = v' a) → (∀ a, 0 < c'' a) → IsPureTranscendentalExtension (i'.comp i) v'' ∧
    (IsGaussExtension i v (fun a => c'' (e (.inl a))) η η' →
      (IsGaussExtension i' v' (fun a => c'' (e (.inr a))) η' η'' ↔ IsGaussExtension (i'.comp i) v'' c'' η η''))
  extM : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'}, IsPureTranscendentalExtension i v →
    (∀ {σ : Type} (τ : SeriesAlgHom k K σ), IsDeformation τ → ∃ τ' : SeriesAlgHom k K' σ, IsDeformation τ' ∧ ExtendsFixing i v τ τ') ∧
    ∀ p : LocalPresentation k K, ∃ p' : LocalPresentation k K', InducesFixing i v p p' ∧ (p.IsGroupLaw → p'.IsGroupLaw)

def TorusSplitsAlongWeightBasis : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K), IsTorusPresentation G tor →
  ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation k K), IsPureTranscendentalExtension (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧
    (∀ a, IsCoordinateTorus (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).IsGroupLaw ∧ (t a).T = 1 ∧
      (∀ η : Desingularization.LogRegularModels.SeminormPoint k K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
      (∀ S R : Subalgebra k K, G.IsInvariant S → S ≤ R → IsLocalSubalgebra R → InHenselization R S (t a).τ) ∧
      ∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f → MapsToUnitMultiple (⊥ : Subalgebra k K) (t a).τ f) ∧
    ∀ R : Subalgebra k K, (∀ a, PreservesCoeffs (t a).τ R) → PreservesCoeffs tor.τ R ∧
      (∀ I : Set K, (∀ a, PreservesCoeffs (t a).τ (Desingularization.LogRegularModels.spanIn R I)) → PreservesCoeffs tor.τ (Desingularization.LogRegularModels.spanIn R I)) ∧
      ∀ x, (∀ a, MapsToUnitMultiple R (t a).τ x) → MapsToUnitMultiple R tor.τ x
end Desingularization.SemistableReduction.CubeTranslations
