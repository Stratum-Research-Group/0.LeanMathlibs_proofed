import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.GaussExtensionRegularity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable logRadiusBound)
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def IsKeptByExtensionsAndVariableTori (P : List (LocalPresentation k K)) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (C' : LogCoordinateSystem η') : Prop :=
  (∀ q ∈ P, ∀ τ' : SeriesAlgHom k K' (Fin q.N), ExtendsFixing i v q.τ τ' → C'.PreservesChart τ') ∧
  ∀ b (τ' : SeriesAlgHom k K' Unit), IsVariableTorus i v b τ' → C'.PreservesChart τ'
end
variable (k : Type u) [Field k]
def ExistsRegularAtMultiGaussExtension (n : ℕ) : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A : Subalgebra k K) (P : List (LocalPresentation k K)) (Ψ : Finset K)
  (A' R₀' Am : Subalgebra k K) (C : LogCoordinateSystem η) (N : ℕ) (x : Fin N → K) (B : SeriesAlgHom k K (Fin N)) (h H : K) (i : K →ₐ[k] K') (u : K')
  (m : ℝ) (η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K') (R' : Subalgebra k K') (ψ : LocalPresentation k K'),
  PreparedChart K₀ χ η A P Ψ A' R₀' Am C x B h → GaussExtensionLiftPreservingCoords η P Am C h H i u m η₁ η' η₁' R' ψ → Algebra.trdeg k K₀ ≤ n →
  ∃ (s : ℕ) (c : Fin s → ℝ), (∀ b, 0 < c b ∧ c b < 1) ∧
    ∀ (K'' : Type u) [Field K''] [Algebra k K''] (i' : K' →ₐ[k] K'') (v : Fin s → K'') (η₁'' : Desingularization.LogRegularModels.SeminormPoint k K''),
      IsPureTranscendentalExtension i' v → IsGaussExtension i' v c η₁' η₁'' → ∀ Φ : Finset K'',
      (∀ g ∈ Φ, ∃ f, C.IsMonomial f ∧ ∃ (a : ℤ) (e : Fin s → ℤ), g = i' (i f) * i' u ^ a * ∏ b, v b ^ e b) →
      ∃ C₁ : LogCoordinateSystem η₁'', C₁.HasMonomialDenominators (Algebra.adjoin k (i' '' (R' : Set K') ∪ Set.range v)) ∧ (∀ g ∈ Φ, C₁.IsAdaptedMonomial g) ∧
        (∀ τ : SeriesAlgHom k K'' (Fin ψ.N), ExtendsFixing i' v ψ.τ τ → C₁.PreservesChart τ) ∧ IsKeptByExtensionsAndVariableTori P (i'.comp i) (Fin.cons (i' u) v) C₁
def ExistsRegularDescendingFromPushed : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) (ψ : LocalPresentation k K) (C₁ : LogCoordinateSystem η₁)
  (p : K), η.R = ⊤ → η₁.R = ⊤ → IsPoint R → η.HasCenter R → p ∈ R → p ≠ 0 → PreservesCoeffs ψ.τ R → MapsToUnitMultiple R ψ.τ p →
  (∀ f ∈ R, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (ψ.τ f)) → C₁.HasMonomialDenominators R → C₁.IsMonomial p → p / ∏ i, C₁.x i ∈ C₁.R → C₁.PreservesChart ψ.τ →
  ∃ C' : LogCoordinateSystem η, C'.HasMonomialDenominators R ∧ (∀ f ∈ C₁.R, ∀ n : ℕ, p ^ n * f ∈ C'.R → f ∈ C'.R) ∧
    (∀ f ∈ C'.R, f ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) C'.R ↔ C'.IsMonomial f) ∧
    ∀ {σ : Type} (τ : SeriesAlgHom k K σ), IsDeformation τ → C₁.PreservesChart τ → (∀ f ∈ R, HasCoeffsIn (away C'.R p : Set K) (τ f)) → C'.PreservesChart τ
def ExistsStableChartAtMultiGaussExtension (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K) (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n →
  ∀ p : K, p ≠ 0 → η.v p < 1 → ∃ (s N : ℕ) (c : Fin s → ℝ), 0 < N ∧ (∀ a, η.v p ^ N < c a ∧ c a < 1) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : Desingularization.LogRegularModels.SeminormPoint k K'), IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' →
      ∃ C' : LogCoordinateSystem η', C'.HasMonomialDenominators (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)) ∧ (∀ a, i p ^ N / v a ∈ C'.R) ∧
        C'.IsMonomial (i p) ∧ i p / ∏ l, C'.x l ∈ C'.R ∧ IsKeptByExtensionsAndVariableTori P i v C'
def TorusCarriedAndCubeTorusOfVariables : Prop := (∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K) (S R : Subalgebra k K),
    IsTorusPresentation G tor → G.IsInvariant S → S ≤ R → IsLocalSubalgebra R → InHenselization R S tor.τ) ∧
  ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (s : ℕ) (e : Fin s ≃ ι)
    (η' : B.Point) (C' : LogCoordinateSystem η'), IsCube A B i v N → IsKeptByExtensionsAndVariableTori [A.c.tor] i (fun a => v (e a)) C' → C'.PreservesChart B.c.tor.τ
variable [Desingularization.PerfectBaseField k]
section
variable {k}
def HasCubeModelSeeing (A : LocalizedFrame k) (w : A.Point) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop :=
  ∃ (s N : ℕ) (c : Fin s → ℝ), 0 < N ∧ (∀ a, Real.exp (-(N : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (e : Fin s ≃ ι), IsCube A B i v (fun _ => N) →
      ∃ W, B.IsStable W ∧ ∀ z ∈ B.F.link, ∀ w' ∈ A.levelSet w, IsRestriction i z w' → (∀ a, z.v (v (e a)) = c a) →
        B.ModelBoundsTaylorNorm W (pullAlong i A.space J) z
end
def LocalPrincipalizationOrCube (n : ℕ) : Prop := ∀ A : LocalizedFrame k, A.effectiveDim ≤ n → ∀ w ∈ A.F.link, ∀ η, A.c.IsGaussPoint w η → η.R = ⊤ → ∀ J, A.IsStable J →
  (∃ I, A.IsStable I ∧ ∃ ξ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, η.HasCenter ξ ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal ξ ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) ξ) ∨ HasCubeModelSeeing A w J
def ExistsModelNearClassOfCube : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.CodimLE m → A.ExistsIdealSeeingOfSmaller m 0 → ∀ w ∈ A.F.link, ∀ J, A.IsStable J → HasCubeModelSeeing A w J →
  ∃ I, A.IsStable I ∧ ∀ w' ∈ A.levelSet w, HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm I J) w'
def AllChartsOfCubeLocalUniformization : Prop := ∀ n, LocalPrincipalizationOrCube k n → HasLocalDominatingModelsUpToDim k n
end Desingularization.SemistableReduction.SingularLocusIdeals
