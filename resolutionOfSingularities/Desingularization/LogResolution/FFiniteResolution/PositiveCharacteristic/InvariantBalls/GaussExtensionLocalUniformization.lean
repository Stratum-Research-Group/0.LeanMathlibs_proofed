import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

def LocalUniformizationAtTorusInvariant (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (A R₀ : Subalgebra k K)
  (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n → ∀ Ψ : Finset K, 0 ∉ Ψ →
  ∃ C : LogRegularLocalRing η, C.IsChart ∧ C.HasMonomialDenominators A ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ

def StableLocalUniformizationOfInvariantBall (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (A R₀ : Subalgebra k K)
  (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n → IsInvariantUnderEtaleBall η → ∀ Ψ : Finset K, 0 ∉ Ψ →
  ∃ C : LogRegularLocalRing η, C.IsChart ∧ C.HasMonomialDenominators A ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ ∀ p ∈ P, C.PreservesRingAndMonomials p.τ

def ChartsAlongAxesAfterGaussExtension (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (A R₀ : Subalgebra k K)
  (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n → IsInvariantUnderEtaleBall η → ∀ Ψ : Finset K, 0 ∉ Ψ →
  ∀ (I : Type) [Finite I] (σ : I → LogRegularLocalRing η) (l : ∀ a, (σ a).CoordinateIndex) (α : I → PowerSeriesHom k K Unit) (cap g : ℝ),
  (∀ a, (σ a).IsCoordinateTranslation (l a) (α a)) → 0 < cap → cap < 1 → 1 < g →
  ∃ (s : ℕ) (c : Fin s → ℝ) (ℓ : I → Fin s), (∀ b, 0 < c b ∧ c b < 1) ∧
    (∀ a, c (ℓ a) ≤ cap ∧ ∀ t, 0 < t → ¬ IsInvariantUnderPolydisc η (fun _ => t) (α a) → c (ℓ a) < t * g) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint k K'),
      IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → ∃ C : LogRegularLocalRing η', C.IsChart ∧
        C.HasMonomialDenominators (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial (i ψ)) ∧ (∀ b, C.IsAdaptedMonomial (v b)) ∧
        (∀ p ∈ P, ∀ τ' : PowerSeriesHom k K' (Fin p.N), IsExtensionFixing i v p.τ τ' → C.PreservesRingAndMonomials τ') ∧
        (∀ b (τ' : PowerSeriesHom k K' Unit), (∀ f, τ' (i f) = MvPowerSeries.C (i f)) →
          (∀ b', τ' (v b') = if b' = b then MvPowerSeries.C (v b') * (1 + X ()) else MvPowerSeries.C (v b')) → C.PreservesRingAndMonomials τ') ∧
        ∀ a (α' : PowerSeriesHom k K' Unit), IsExtensionFixing i v (α a) α' → C.PreservesRingAndMonomials (rescaleFamily (fun _ => v (ℓ a)) α') ∧
          (c (ℓ a) < cap → MovesVisibly C.R (Set.range C.x) (rescaleFamily (fun _ => v (ℓ a)) α'))

def ToricRefinement : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : SeminormPoint k K) (C : LogRegularLocalRing η) (Ψ : Finset K), η.R = ⊤ → C.IsChart → (∀ ψ ∈ Ψ, C.IsMonomial ψ) →
  ∃ C' : LogRegularLocalRing η, C'.IsChart ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ C'.c = C.c ∧ C.R ≤ C'.R ∧ (∀ f, C.IsMonomial f → C'.IsMonomial f) ∧
    (∀ f, C.IsAdaptedMonomial f → C'.IsAdaptedMonomial f) ∧ (∀ A, C.HasMonomialDenominators A → C'.HasMonomialDenominators A) ∧ ∀ {σ : Type} (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ → C.PreservesRingAndMonomials τ → C'.PreservesRingAndMonomials τ

structure MoveAlgebraicity : Prop where
  car : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R S : Subalgebra k K}, IsLocalSubalgebra R → IsFractionSubalgebra S → IsConstantCoeffSection τ → IsCarriedBy R S τ → MovesPBasisRationally k τ
  car_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : K → MvPowerSeries σ K) {R R' S : Subalgebra k K}, Dominates R' R → IsCarriedBy R S τ → IsCarriedBy R' S τ
  car_ext : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K') (τ : PowerSeriesHom k K σ)
    (τ' : PowerSeriesHom k K' σ) {R S : Subalgebra k K} {R' : Subalgebra k K'}, IsExtensionFixing i v τ τ' →
    IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ → IsLocalSubalgebra R' → Dominates R' (R.map i) →
    (∀ a, v a ∈ R') → IsCarriedBy R S τ → IsCarriedBy R' (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) τ'
  ofAlg : ∀ {K : Type u} [Field K] [Algebra k K] (p : LocalPresentation k K) (A R : Subalgebra k K), GlobalPresentations.IsAffineChart A → p.IsAdaptedToChart A → R ∈ spec A → p.T ∈ nonUnitsIn R →
    MovesPBasisRationally k p.τ → ∃ S, A ≤ S ∧ IsCarriedBy R S p.τ

structure GaussExtensionProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ)
    (η : SeminormPoint k K), IsPureTranscendentalBy i v → IsFractionSubalgebra η.R → (∀ a, 0 < c a) → ∃! η', IsGaussExtension i v c η η'
  top : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : SeminormPoint k K} {η' : SeminormPoint k K'}, IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) → (η'.R = ⊤ ↔ η.R = ⊤) ∧ ∀ a, IsUnitIn η'.R (v a)
  fixesRadius_extension_iff : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : SeminormPoint k K} {η' : SeminormPoint k K'} (τ : PowerSeriesHom k K σ) (τ' : PowerSeriesHom k K' σ) {ρ : σ → ℝ}, IsPureTranscendentalBy i v → IsGaussExtension i v c η η' →
    (∀ a, 0 ≤ c a) → (∀ s, 0 ≤ ρ s) → IsConstantCoeffSection τ → IsExtensionFixing i v τ τ' → (IsInvariantUnderPolydisc η' ρ τ' ↔ IsInvariantUnderPolydisc η ρ τ)
  tor : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {η : SeminormPoint k K} {η' : SeminormPoint k K'} (τ' : PowerSeriesHom k K' σ), IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 ≤ c a) →
    (∀ f, τ' (i f) = C (i f)) → (∀ a, IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') τ' (v a)) → IsInvariantUnderUnitPolydisc η' τ'
  ofTor : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Fintype ι] [DecidableEq ι] {i : K →ₐ[k] K'} {v : ι → K'}
    {η : SeminormPoint k K} {η' : SeminormPoint k K'} (τ' : PowerSeriesHom k K' ι) (S : Subalgebra k K), IsPureTranscendentalBy i v → IsRestriction i η' η → IsLocalizationOf S η.R →
    IsLocalizationOf (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) η'.R →
    (∀ f, τ' (i f) = C (i f)) → (∀ a, τ' (v a) = C (v a) * (1 + X a)) → IsInvariantUnderUnitPolydisc η' τ' → IsGaussExtension i v (fun a => η'.v (v a)) η η'
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {K' K'' : Type u} [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] {ι ι' ι'' : Type} {i : K →ₐ[k] K'}
    {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''} {v'' : ι'' → K''} {c'' : ι'' → ℝ} (e : ι ⊕ ι' ≃ ι'')
    {η : SeminormPoint k K} {η' : SeminormPoint k K'} {η'' : SeminormPoint k K''}, IsPureTranscendentalBy i v → IsPureTranscendentalBy i' v' → (∀ a, v'' (e (.inl a)) = i' (v a)) →
    (∀ a, v'' (e (.inr a)) = v' a) → (∀ a, 0 < c'' a) → IsPureTranscendentalBy (i'.comp i) v'' ∧
    (IsGaussExtension i v (fun a => c'' (e (.inl a))) η η' →
      (IsGaussExtension i' v' (fun a => c'' (e (.inr a))) η' η'' ↔ IsGaussExtension (i'.comp i) v'' c'' η η''))
  extM : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'}, IsPureTranscendentalBy i v →
    (∀ {σ : Type} (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ → ∃ τ' : PowerSeriesHom k K' σ, IsConstantCoeffSection τ' ∧ IsExtensionFixing i v τ τ') ∧
    ∀ p : LocalPresentation k K, ∃ p' : LocalPresentation k K', InducesFixingVariables i v p p' ∧ (p.IsGroupLaw → p'.IsGroupLaw)

def TorusSplitsAlongWeightBasis : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K), IsTorusPresentation G tor →
  ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation k K), IsPureTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧
    (∀ a, IsTorusFamily (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).IsGroupLaw ∧ (t a).T = 1 ∧
      (∀ η : SeminormPoint k K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
      (∀ S R : Subalgebra k K, G.IsGradedSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsCarriedBy R S (t a).τ) ∧
      ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) (t a).τ f) ∧
    ∀ R : Subalgebra k K, (∀ a, Preserves (t a).τ R) → Preserves tor.τ R ∧
      (∀ I : Set K, (∀ a, Preserves (t a).τ (spanIn R I)) → Preserves tor.τ (spanIn R I)) ∧
      ∀ x, (∀ a, IsUnitMultiple R (t a).τ x) → IsUnitMultiple R tor.τ x
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
