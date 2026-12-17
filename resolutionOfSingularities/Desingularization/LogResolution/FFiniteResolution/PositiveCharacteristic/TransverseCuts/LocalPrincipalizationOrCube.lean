import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.GaussLifts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable logBound)
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def PreservedByExtensionsAndAllTori (P : List (LocalPresentation k K)) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') {η' : SeminormPoint k K'} (C' : LogRegularLocalRing η') : Prop :=
  (∀ q ∈ P, ∀ τ' : PowerSeriesHom k K' (Fin q.N), IsExtensionFixing i v q.τ τ' → C'.PreservesRingAndMonomials τ') ∧
  ∀ b (τ' : PowerSeriesHom k K' Unit), IsTorusOfVariable i v b τ' → C'.PreservesRingAndMonomials τ'
end
variable (k : Type u) [Field k]
def ExistsChartAfterAdjoiningVariables (n : ℕ) : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (A : Subalgebra k K) (P : List (LocalPresentation k K)) (Ψ : Finset K)
  (A' R₀' Am : Subalgebra k K) (C : LogRegularLocalRing η) (N : ℕ) (x : Fin N → K) (B : PowerSeriesHom k K (Fin N)) (h H : K) (i : K →ₐ[k] K') (u : K')
  (m : ℝ) (η₁ : SeminormPoint k K) (η' η₁' : SeminormPoint k K') (R' : Subalgebra k K') (ψ : LocalPresentation k K'),
  ChartBallPreparation K₀ χ η A P Ψ A' R₀' Am C x B h → IsGaussLift η P Am C h H i u m η₁ η' η₁' R' ψ → Algebra.trdeg k K₀ ≤ n →
  ∃ (s : ℕ) (c : Fin s → ℝ), (∀ b, 0 < c b ∧ c b < 1) ∧
    ∀ (K'' : Type u) [Field K''] [Algebra k K''] (i' : K' →ₐ[k] K'') (v : Fin s → K'') (η₁'' : SeminormPoint k K''),
      IsPureTranscendentalBy i' v → IsGaussExtension i' v c η₁' η₁'' → ∀ Φ : Finset K'',
      (∀ g ∈ Φ, ∃ f, C.IsMonomial f ∧ ∃ (a : ℤ) (e : Fin s → ℤ), g = i' (i f) * i' u ^ a * ∏ b, v b ^ e b) →
      ∃ C₁ : LogRegularLocalRing η₁'', C₁.HasMonomialDenominators (Algebra.adjoin k (i' '' (R' : Set K') ∪ Set.range v)) ∧ (∀ g ∈ Φ, C₁.IsAdaptedMonomial g) ∧
        (∀ τ : PowerSeriesHom k K'' (Fin ψ.N), IsExtensionFixing i' v ψ.τ τ → C₁.PreservesRingAndMonomials τ) ∧ PreservedByExtensionsAndAllTori P (i'.comp i) (Fin.cons (i' u) v) C₁
def ExistsStableChartAtMultiGaussExtension (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : SeminormPoint k K) (A R₀ : Subalgebra k K) (P : List (LocalPresentation k K)), TorusInvariantData K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n →
  IsInvariantUnderEtaleBall η → ∀ p : K, p ≠ 0 → η.v p < 1 → ∃ (s N : ℕ) (c : Fin s → ℝ), 0 < N ∧ (∀ a, η.v p ^ N < c a ∧ c a < 1) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint k K'), IsPureTranscendentalBy i v → IsGaussExtension i v c η η' →
      ∃ C' : LogRegularLocalRing η', C'.HasMonomialDenominators (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)) ∧ (∀ a, i p ^ N / v a ∈ C'.R) ∧
        C'.IsMonomial (i p) ∧ i p / ∏ l, C'.x l ∈ C'.R ∧ PreservedByExtensionsAndAllTori P i v C'
def TorusCarriedAndCubeTorusOfVariables : Prop := (∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K) (S R : Subalgebra k K),
    IsTorusPresentation G tor → G.IsGradedSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsCarriedBy R S tor.τ) ∧
  ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (s : ℕ) (e : Fin s ≃ ι)
    (η' : B.Point) (C' : LogRegularLocalRing η'), IsCube A B i v N → PreservedByExtensionsAndAllTori [A.c.tor] i (fun a => v (e a)) C' → C'.PreservesRingAndMonomials B.c.tor.τ
variable [Desingularization.LogResolution.FFiniteCharPos k]
section
variable {k}
def CubeResolvesIdealOverClass (A : LocalizedFrame k) (w : A.Point) (J : IdealSheaf k A.K) : Prop :=
  ∃ (s N : ℕ) (c : Fin s → ℝ), 0 < N ∧ (∀ a, Real.exp (-(N : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (e : Fin s ≃ ι), IsCube A B i v (fun _ => N) →
      ∃ W, B.IsStable W ∧ ∀ z ∈ B.F.normalizedTube, ∀ w' ∈ A.levelSet w, IsRestriction i z w' → (∀ a, z.v (v (e a)) = c a) →
        B.IsDominatedAt W (pullbackIdeal i A.space J) z
end
def LocalPrincipalizationOrCube (n : ℕ) : Prop := ∀ A : LocalizedFrame k, A.effectiveDim ≤ n → ∀ w ∈ A.F.normalizedTube, ∀ η, A.c.IsGaussPoint w η → η.R = ⊤ → IsInvariantUnderEtaleBall η → ∀ J, A.IsStable J →
  (∃ I, A.IsStable I ∧ ∃ ξ ∈ normalizedBlowup A.space I, η.HasCenterOn ξ ∧ IsLogRegular A.boundaryIdeal ξ ∧ IsPrincipalAt (pullback A.space J) ξ) ∨ CubeResolvesIdealOverClass A w J
def ChartsOfCubeWithIrrationalRatio : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.HasCodimLE m → A.ResolvedForSmaller m 0 → ∀ w ∈ A.F.normalizedTube, ∀ J a b, A.IsStable J → A.IsStable a → A.IsStable b →
  Irrational (A.logIdealNorm a w - A.logIdealNorm b w) → CubeResolvesIdealOverClass A w (mulIdeal J (mulIdeal a b)) →
  ∃ I, A.IsStable I ∧ ∀ w' ∈ A.levelSet w, IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt I J) w'
def ChartsOfLocalPrincipalizationOrCube : Prop := ∀ n, LocalPrincipalizationOrCube k n → HasChartsOfEffectiveDimLE k n
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
