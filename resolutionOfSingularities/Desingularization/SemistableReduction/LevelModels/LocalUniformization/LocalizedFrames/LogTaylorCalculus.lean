import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.SaturationOfAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

structure AlgebraicLemmas : Prop where
  standing_hypotheses : ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses vk
  base : CommutativeAlgebra.SpecLocalizationProperties vk
  grad : CommutativeAlgebra.GradedSubalgebraProperties vk
  var : CommutativeAlgebra.VarietyProperties vk
  idls : CommutativeAlgebra.IdealSheafProperties vk
  icl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk
  iclInv : CommutativeAlgebra.IntegralClosureIdealInvariant vk
  valTest : CommutativeAlgebra.ValuativeTest vk
  normalizedBlowup_properties : CommutativeAlgebra.NormalizedBlowupProperties vk
  nbl2 : CommutativeAlgebra.NormalizedBlowupUniversalProperty vk
  closeGen : CommutativeAlgebra.ExtendByClosureProperties vk
  valuation_point : CommutativeAlgebra.ValuationPointProperties vk
  model : CommutativeAlgebra.ModelProperties vk
  krull : CommutativeAlgebra.KrullDomainProperty vk
  tubeTopology : CommutativeAlgebra.TubeTopology vk
  trdegResidueFieldBound : TrdegResidueFieldBound vk
  goodChart : CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk
  chartGood : CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk
  chartSat : CommutativeAlgebra.LogCharts.LogChartBaseChange vk
  chartTaylor : CommutativeAlgebra.LogCharts.LogChartTaylorExistsUnique vk
  monoForm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk
  monoUnit : CommutativeAlgebra.LogCharts.TaylorCoeffSpanOfMemRadical vk
  monomialsMemMono : CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk
  torusAut : CommutativeAlgebra.LogCharts.TorusActsByAlgEquiv vk
  reparam : CommutativeAlgebra.LogCharts.GaussNormCoeffSpanOfSubstReparam vk
  taylorPt : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk
  sepBasis : CommutativeAlgebra.LogCharts.LogCoordIsSeparatingTranscendenceBasis vk
  mLocal : CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms vk
  codimBoundBlowupGoodLocus : CodimBoundBlowupAndGoodLocus vk
  cut : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationAdjoinIsPolytopeMonoid vk

structure CubeFamilyProperties : Prop where
  cubeEx : ExistsCube vk
  cube_properties : CubeProperties vk
  cubeGood : CubeHasLogCoordinates vk
  torMono : WallWeightIdealIsMonomial vk
  torify : WallTorification vk
  quot : WallQuotient vk
  locEx : ExistsLocalization vk
  localization_properties : LocalizationProperties vk
  cod0 : StableIdealsRelatedOfCodimZero vk
  ballEx : ExistsAppendBallFamily vk
  ballCod : CodimLEOfBallFamily vk
  ballDn : DiffNormLeOfBallFamily vk

def TaylorMapComputesNorms : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X, ∀ R, IsCenterOnModel F s w R → ∀ (c : LogCoordinates R (pullback F.X F.π R))
  (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K), (∀ f, constantCoeff (τ f) = f) → IsLogTranslation c 1 τ →
  (∀ n, (∀ f ∈ pullback F.X J R, ∀ d, Finsupp.degree d ≤ n → w.v (coeff d (τ f)) ≤ maxTaylorCoeffNorm F s J n w) ∧
    ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ w.v (coeff d (τ f)) = maxTaylorCoeffNorm F s J n w) ∧
  ∀ r, 0 ≤ r → r ≤ 1 → (∀ f ∈ pullback F.X J R, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ supNormOnBall F s J r w) ∧
    ∃ f ∈ pullback F.X J R, ∃ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d = supNormOnBall F s J r w

def LogOrderNumericalProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X,
  (ModelBoundsIdealAt F s J w ↔ HasLogCoordinatesAtCenter F s w ∧ supNormOnBall F s J 1 w ≤ idealNorm F.X J w) ∧ (HasLogCoordinatesAtCenter F s w →
  maxTaylorCoeffNorm F s J 0 w = idealNorm F.X J w ∧ 0 < idealNorm F.X J w ∧ Monotone (fun n => maxTaylorCoeffNorm F s J n w) ∧
  (∀ n, maxTaylorCoeffNorm F s J n w ≤ supNormOnBall F s J 1 w) ∧ supNormOnBall F s J 1 w ≤ 1 ∧ supNormOnBall F s J 0 w = idealNorm F.X J w ∧
  (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxTaylorCoeffNorm F s J n w * r ^ n ≤ supNormOnBall F s J r w) ∧ ∃ n, maxTaylorCoeffNorm F s J n w * r ^ n = supNormOnBall F s J r w) ∧
  (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → supNormOnBall F s J r w ≤ supNormOnBall F s J r' w) ∧
  (∀ t, (∀ r, 0 ≤ r → r < 1 → supNormOnBall F s J r w ≤ t) → supNormOnBall F s J 1 w ≤ t) ∧
  ∀ g, BoundaryIdealIsPrincipal F → F.IsAdmissibleIdeal F.X g → IsPrincipalAtCenter F s g w → (∀ n, maxTaylorCoeffNorm F s (idealMul J g) n w = maxTaylorCoeffNorm F s J n w * idealNorm F.X g w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall F s (idealMul J g) r w = supNormOnBall F s J r w * idealNorm F.X g w)

def LogOrderBoundedOnGoodLocus : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (s J : IdealSheaf vk K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∃ ν, ∀ w ∈ F.tube F.X, HasLogCoordinatesAtCenter F s w → maxTaylorCoeffNorm F s J ν w = supNormOnBall F s J 1 w

def ExistsGaussPointOfBall : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (s : IdealSheaf vk K),
  BoundaryIdealIsPrincipal F → F.IsAdmissibleIdeal F.X s → ∀ w ∈ F.tube F.X, ∀ R, IsCenterOnModel F s w R → HasLogCoordinates (pullback F.X F.π) R → ∀ r, 0 ≤ r → r ≤ 1 →
  ∃ η ∈ F.tube F.X, ∃ R', IsCenterOnModel F s η R' ∧ R ≤ R' ∧ HasLogCoordinates (pullback F.X F.π) R' ∧ (r < 1 → R' = R) ∧
    (∀ m ∈ monomials (pullback F.X F.π) R, η.v m = w.v m) ∧ ∀ J, F.IsAdmissibleIdeal F.X J → idealNorm F.X J η = supNormOnBall F s J r w ∧
      ∀ r', 0 ≤ r' → r' ≤ 1 → supNormOnBall F s J r' η = supNormOnBall F s J (max r r') w

structure LogBlowupProperties : Prop where
  refl : ∀ {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {R}, CommutativeAlgebra.IsPoint R → IsPointOfLogBlowup π R R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s R S T}, BoundaryIdealIsPrincipal F → F.IsAdmissibleIdeal F.X s →
    R ∈ normalizedBlowup F.X s → HasLogCoordinates (pullback F.X F.π) R → IsPointOfLogBlowup (pullback F.X F.π) R S → IsPointOfLogBlowup (pullback F.X F.π) S T → IsPointOfLogBlowup (pullback F.X F.π) R T
  good : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' w R S}, BoundaryIdealIsPrincipal F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → w ∈ F.tube F.X → IsCenterOnModel F s w R → IsCenterOnModel F s' w S → HasLogCoordinates (pullback F.X F.π) R → IsPointOfLogBlowup (pullback F.X F.π) R S →
    HasLogCoordinates (pullback F.X F.π) S ∧ PointwiseEquivalent F s s' w ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxTaylorCoeffNorm F s' J n w = maxTaylorCoeffNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall F s' J r w = supNormOnBall F s J r w
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' w R S} {T : Set K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → w ∈ F.tube F.X → IsCenterOnModel F s w R → IsCenterOnModel F s' w S → Dominates S R → T ⊆ monomials (pullback F.X F.π) R →
    integralClosureIdeal R (pullback F.X s' R) = integralClosureIdeal R T → IsPointOfLogBlowup (pullback F.X F.π) R S
  base : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' W w y y' x x'}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → F.IsAdmissibleIdeal F.X W → w ∈ F.tube F.X → IsCenterOnModel F s w y → IsCenterOnModel F s' w y' → IsCenterOnModel F W w x → IsCenterOnModel F (idealMul W s') w x' →
    IsPointOfLogBlowup (pullback F.X F.π) y y' → Dominates x y → IsPointOfLogBlowup (pullback F.X F.π) x x'

structure CenterProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s w}, F.IsAdmissibleIdeal F.X s → w ∈ F.tube F.X →
    ∃! R, IsCenterOnModel F s w R
  dom : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' w R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    w ∈ F.tube F.X → IsCenterOnModel F s w R → IsCenterOnModel F s' w S → (Dominates S R ↔ IsPrincipalAt (pullback F.X s) S)
  pr_mul : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → (IsPrincipalAt (pullback F.X (idealMul a b)) R ↔ IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R)
  pr_up : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' a R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    R ∈ normalizedBlowup F.X s → S ∈ normalizedBlowup F.X s' → Dominates S R → IsPrincipalAt (pullback F.X a) R → IsPrincipalAt (pullback F.X a) S
  pr_mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X a) R → ∃ m ∈ monomials (pullback F.X F.π) R, pullback F.X a R = span R {m} ∧
      ∀ w ∈ F.tube {R}, idealNorm F.X a w = w.v m
  pr_see : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a w}, BoundaryIdealIsPrincipal F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → w ∈ F.tube F.X → HasLogCoordinatesAtCenter F s w → IsPrincipalAtCenter F s a w → ModelBoundsIdealAt F s a w
  pr_of_norm : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a R} {N : ℕ} {m₁ m₂ : K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → R ∈ normalizedBlowup F.X s → 0 < N → m₁ ∈ monomials (pullback F.X F.π) R → m₂ ∈ monomials (pullback F.X F.π) R →
    (∀ w ∈ F.tube {R}, idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) → IsPrincipalAt (pullback F.X a) R
  pr_of_le : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X b) R →
    (∀ w' ∈ F.tube {R}, idealNorm F.X a w' ≤ idealNorm F.X b w') → w ∈ F.tube {R} → idealNorm F.X a w = idealNorm F.X b w →
    pullback F.X a R = pullback F.X b R
  level : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X (idealAdd a b)) R → w ∈ F.tube {R} →
    (pullback F.X b R ⊆ pullback F.X a R ↔ idealNorm F.X b w ≤ idealNorm F.X a w)
  opens : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s a b}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → ∀ V ∈ [{R ∈ normalizedBlowup F.X s | HasLogCoordinates (pullback F.X F.π) R},
      {R ∈ normalizedBlowup F.X s | IsPrincipalAt (pullback F.X a) R}, {R ∈ normalizedBlowup F.X s | pullback F.X b R ⊆ pullback F.X a R}],
    IsOpenSubspace V (normalizedBlowup F.X s) ∧ F.G.IsCoveredByHomogeneousCharts V ∧ ⊤ ∈ V
  inter : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s V V'}, F.IsAdmissibleIdeal F.X s →
    IsOpenSubspace V (normalizedBlowup F.X s) → F.G.IsCoveredByHomogeneousCharts V → IsOpenSubspace V' (normalizedBlowup F.X s) → F.G.IsCoveredByHomogeneousCharts V' →
    (IsOpenSubspace (V ∩ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByHomogeneousCharts (V ∩ V')) ∧ IsOpenSubspace (V ∪ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByHomogeneousCharts (V ∪ V')
  pre : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' V}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    IsOpenSubspace V (normalizedBlowup F.X s) → F.G.IsCoveredByHomogeneousCharts V →
    IsOpenSubspace {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} (normalizedBlowup F.X s') ∧ F.G.IsCoveredByHomogeneousCharts {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y}

structure VisibilityProperties : Prop where
  step : ∀ (A : LocalizedFrame vk) s J, A.IsStableIdeal s → A.IsStableIdeal J → ∃ s', A.IsStableIdeal s' ∧ IsLogRefinement A.F s s' ∧
    ∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt s J w → IsPrincipalAtCenter A.F s' J w
  characterDegree : ∀ (A : LocalizedFrame vk) (n : ℕ) s₀ (s : Fin n → IdealSheaf vk A.K), A.IsStableIdeal s₀ → (∀ l, A.IsStableIdeal (s l)) →
    ∃ (s₀' : IdealSheaf vk A.K) (s' : Fin n → IdealSheaf vk A.K), A.IsStableIdeal s₀' ∧ IsLogRefinement A.F s₀ s₀' ∧ ∀ l, A.IsStableIdeal (s' l) ∧ IsLogRefinement A.F (s l) (s' l) ∧
      ∀ w ∈ A.F.tube A.variety, A.EquivalentAt (s l) s₀ w → ∃ R, IsCenterOnModel A.F (s' l) w R ∧ IsCenterOnModel A.F s₀' w R
  trans : ∀ (A : LocalizedFrame vk) t s J, A.IsStableIdeal t → A.IsStableIdeal s → A.IsStableIdeal J → ∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt t s w → A.BoundsIdealAt s J w → A.BoundsIdealAt t J w
  eqv : ∀ (A : LocalizedFrame vk) s s' J, A.IsStableIdeal s → A.IsStableIdeal s' → A.F.IsAdmissibleIdeal A.variety J → ∀ w ∈ A.F.tube A.variety, A.EquivalentAt s s' w →
    (∀ n, maxTaylorCoeffNorm A.F s' J n w = maxTaylorCoeffNorm A.F s J n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall A.F s' J r w = supNormOnBall A.F s J r w
  ops : ∀ (A : LocalizedFrame vk) s a b, A.F.IsAdmissibleIdeal A.variety s → A.F.IsAdmissibleIdeal A.variety a → A.F.IsAdmissibleIdeal A.variety b → ∀ w ∈ A.F.tube A.variety,
    (A.BoundsIdealAt s (idealMul a b) w ↔ A.BoundsIdealAt s a w ∧ A.BoundsIdealAt s b w) ∧ (A.BoundsIdealAt s a w → A.BoundsIdealAt s b w → A.BoundsIdealAt s (idealAdd a b) w) ∧
    (∀ n, 0 < n → (A.BoundsIdealAt s (idealPow a n) w ↔ A.BoundsIdealAt s a w)) ∧ (A.BoundsIdealAt s A.unitIdeal w ↔ HasLogCoordinatesAtCenter A.F s w) ∧ (A.BoundsIdealAt s a w → HasLogCoordinatesAtCenter A.F s w) ∧
    (HasLogCoordinatesAtCenter A.F s w → A.BoundsIdealAt s s w ∧ A.BoundsIdealAt s A.F.π w)
  gauss : ∀ (A : LocalizedFrame vk) s, A.F.IsAdmissibleIdeal A.variety s → ∀ w ∈ A.F.normalizedTube, HasLogCoordinatesAtCenter A.F s w → ∃ η ∈ A.F.normalizedTube, ∀ J, A.F.IsAdmissibleIdeal A.variety J →
    (A.BoundsIdealAt s J w ↔ A.idealNorm J η = A.idealNorm J w)
  st : ∀ (A : LocalizedFrame vk), A.IsStableIdeal A.unitIdeal ∧ A.IsStableIdeal A.F.π ∧ ∀ a b, A.IsStableIdeal a → A.IsStableIdeal b → A.IsStableIdeal (idealMul a b) ∧ A.IsStableIdeal (idealAdd a b) ∧
    ∀ n, A.IsStableIdeal (idealPow a n)
  up : ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
    ∀ s J, A.F.IsAdmissibleIdeal A.variety s → A.F.IsAdmissibleIdeal A.variety J → ∀ u ∈ B.F.tube B.variety, ∀ w, IsRestriction i u w → HasLogCoordinatesAtCenter A.F s w →
    (B.BoundsIdealAt (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) u ↔ A.BoundsIdealAt s J w)

structure LogTaylorCalculus : Prop where
  taylor_expansion : TaylorMapComputesNorms vk
  num : LogOrderNumericalProperties vk
  bound : LogOrderBoundedOnGoodLocus vk
  ballPt : ExistsGaussPointOfBall vk
  lb : LogBlowupProperties vk
  cn : CenterProperties vk
  see : VisibilityProperties vk
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
