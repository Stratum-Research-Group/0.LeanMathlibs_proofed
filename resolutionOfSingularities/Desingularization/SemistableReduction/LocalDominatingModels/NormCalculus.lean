import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

structure LocalAlgebraInputs : Prop where
  resolutionHypotheses_of_logRegularChartProperties : GermFamilies.ResolutionHypotheses.Hypotheses k
  base : BirationalAlgebra.SubalgebraSpectrumProperties k
  grad : BirationalAlgebra.GradingProperties k
  var : BirationalAlgebra.NormalVarietyProperties k
  idls : BirationalAlgebra.CoherentIdealProperties k
  icl : BirationalAlgebra.IntegralClosureProperties k
  iclInv : BirationalAlgebra.IntegralClosureInvariant k
  valTest : BirationalAlgebra.ValuativeCriterion k
  normalizedBlowupChartDescription : BirationalAlgebra.NormalizedBlowupChartDescription k
  nbl2 : BirationalAlgebra.NormalizedBlowupProperties k
  closeGen : BirationalAlgebra.ClosureExtensionProperties k
  valuation_point : BirationalAlgebra.SeminormPointProperties k
  model : BirationalAlgebra.NormalizedBlowupModelProperties k
  krull : BirationalAlgebra.KrullProperty k
  tubeTopology : BirationalAlgebra.TubeTopology k
  trdegResidueEqEffPlusRank : TrdegResidueEqEffPlusRank k
  goodChart : BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k
  chartGood : BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k
  chartSat : BirationalAlgebra.LogCharts.LogChartSaturatedExtension k
  chartTaylor : BirationalAlgebra.LogCharts.LogChartTaylorExistsUnique k
  monoForm : BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k
  monoUnit : BirationalAlgebra.LogCharts.TaylorPreservesMonomialDivisor k
  monomialsMemMono : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k
  torusAut : BirationalAlgebra.LogCharts.TorusActsByAutomorphisms k
  reparam : BirationalAlgebra.LogCharts.ReparametrizationGaussNorm k
  taylorPt : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k
  sepBasis : BirationalAlgebra.LogCharts.LogCoordSeparatingTranscendenceBasis k
  mLocal : BirationalAlgebra.LogCharts.TaylorStableIdealMonomial k
  codimLEBlowupAndUnitIdeal : CodimLEBlowupAndUnitIdeal k

structure CubeTorusBallProperties : Prop where
  cubeEx : ExistsCube k
  cubeProperties : CubeProperties k
  cubeGood : CubePreservesGood k
  torMono : TorusWeightIsMonomial k
  torify : ExistsWallTorification k
  quot : ExistsWallQuotient k
  locEx : ExistsLocalization k
  localizationProperties : LocalizationProperties k
  cod0 : DetectsOfCodimZero k
  ballEx : ExistsBallFamilyExtension k
  ballCod : BallFamilyCodimLE k
  ballDn : BallFamilyHasseNormLE k

def TaylorMapComputesDerivNormAndBallSup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X, ∀ R, IsCenterOnNormalizedBlowup F s w R → ∀ (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
  (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K), (∀ f, constantCoeff (τ f) = f) → IsLogTranslation c 1 τ →
  (∀ n, (∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∀ d, Finsupp.degree d ≤ n → w.v (coeff d (τ f)) ≤ maxDerivNorm F s J n w) ∧
    ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ w.v (coeff d (τ f)) = maxDerivNorm F s J n w) ∧
  ∀ r, 0 ≤ r → r ≤ 1 → (∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ ballSup F s J r w) ∧
    ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d = ballSup F s J r w

def TaylorNormNumericalProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X,
  (ModelBoundsTaylorNorm F s J w ↔ IsLogRegularAtCenterOnBlowup F s w ∧ ballSup F s J 1 w ≤ Desingularization.LogRegularModels.idealNorm F.X J w) ∧ (IsLogRegularAtCenterOnBlowup F s w →
  maxDerivNorm F s J 0 w = Desingularization.LogRegularModels.idealNorm F.X J w ∧ 0 < Desingularization.LogRegularModels.idealNorm F.X J w ∧ Monotone (fun n => maxDerivNorm F s J n w) ∧
  (∀ n, maxDerivNorm F s J n w ≤ ballSup F s J 1 w) ∧ ballSup F s J 1 w ≤ 1 ∧ ballSup F s J 0 w = Desingularization.LogRegularModels.idealNorm F.X J w ∧
  (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxDerivNorm F s J n w * r ^ n ≤ ballSup F s J r w) ∧ ∃ n, maxDerivNorm F s J n w * r ^ n = ballSup F s J r w) ∧
  (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → ballSup F s J r w ≤ ballSup F s J r' w) ∧
  (∀ t, (∀ r, 0 ≤ r → r < 1 → ballSup F s J r w ≤ t) → ballSup F s J 1 w ≤ t) ∧
  ∀ g, IsPrincipalUniformizer F → F.IsAdmissibleIdeal F.X g → IsPrincipalAtCenterOnBlowup F s g w → (∀ n, maxDerivNorm F s (mulIdeal J g) n w = maxDerivNorm F s J n w * Desingularization.LogRegularModels.idealNorm F.X g w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s (mulIdeal J g) r w = ballSup F s J r w * Desingularization.LogRegularModels.idealNorm F.X g w)

def LogOrderBoundedOnGoodLocus : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s J : Desingularization.LogRegularModels.IdealSheaf k K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∃ ν, ∀ w ∈ F.tube F.X, IsLogRegularAtCenterOnBlowup F s w → maxDerivNorm F s J ν w = ballSup F s J 1 w

def GaussPointOfBallExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (s : Desingularization.LogRegularModels.IdealSheaf k K),
  IsPrincipalUniformizer F → F.IsAdmissibleIdeal F.X s → ∀ w ∈ F.tube F.X, ∀ R, IsCenterOnNormalizedBlowup F s w R → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R → ∀ r, 0 ≤ r → r ≤ 1 →
  ∃ η ∈ F.tube F.X, ∃ R', IsCenterOnNormalizedBlowup F s η R' ∧ R ≤ R' ∧ Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R' ∧ (r < 1 → R' = R) ∧
    (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R, η.v m = w.v m) ∧ ∀ J, F.IsAdmissibleIdeal F.X J → Desingularization.LogRegularModels.idealNorm F.X J η = ballSup F s J r w ∧
      ∀ r', 0 ≤ r' → r' ≤ 1 → ballSup F s J r' η = ballSup F s J (max r r') w

structure LocalLogBlowupProperties : Prop where
  refl : ∀ {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {R}, BirationalAlgebra.IsPoint R → IsLogBlowupPoint π R R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s R S T}, IsPrincipalUniformizer F → F.IsAdmissibleIdeal F.X s →
    R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R → IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S → IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) S T → IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R T
  good : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' w R S}, IsPrincipalUniformizer F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → w ∈ F.tube F.X → IsCenterOnNormalizedBlowup F s w R → IsCenterOnNormalizedBlowup F s' w S → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R → IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S →
    Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧ BoundsMutually F s s' w ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxDerivNorm F s' J n w = maxDerivNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s' J r w = ballSup F s J r w
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' w R S} {T : Set K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → w ∈ F.tube F.X → IsCenterOnNormalizedBlowup F s w R → IsCenterOnNormalizedBlowup F s' w S → Desingularization.LogRegularModels.Dominates S R → T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R →
    Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.pullback F.X s' R) = Desingularization.LogRegularModels.integralClosureIdeal R T → IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S
  base : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' W w y y' x x'}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → F.IsAdmissibleIdeal F.X W → w ∈ F.tube F.X → IsCenterOnNormalizedBlowup F s w y → IsCenterOnNormalizedBlowup F s' w y' → IsCenterOnNormalizedBlowup F W w x → IsCenterOnNormalizedBlowup F (mulIdeal W s') w x' →
    IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) y y' → Desingularization.LogRegularModels.Dominates x y → IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) x x'

structure CenterPrincipalityOpennessProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s w}, F.IsAdmissibleIdeal F.X s → w ∈ F.tube F.X →
    ∃! R, IsCenterOnNormalizedBlowup F s w R
  dom : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' w R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    w ∈ F.tube F.X → IsCenterOnNormalizedBlowup F s w R → IsCenterOnNormalizedBlowup F s' w S → (Desingularization.LogRegularModels.Dominates S R ↔ IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) S)
  pr_mul : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    F.IsAdmissibleIdeal F.X b → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → (IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X (mulIdeal a b)) R ↔ IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X b) R)
  pr_up : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' a R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' → Desingularization.LogRegularModels.Dominates S R → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) S
  pr_mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R → ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R, Desingularization.LogRegularModels.pullback F.X a R = Desingularization.LogRegularModels.spanIn R {m} ∧
      ∀ w ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w = w.v m
  pr_see : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a w}, IsPrincipalUniformizer F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → w ∈ F.tube F.X → IsLogRegularAtCenterOnBlowup F s w → IsPrincipalAtCenterOnBlowup F s a w → ModelBoundsTaylorNorm F s a w
  pr_of_norm : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a R} {N : ℕ} {m₁ m₂ : K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → 0 < N → m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R → m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R →
    (∀ w ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R
  pr_of_le : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X b) R →
    (∀ w' ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w' ≤ Desingularization.LogRegularModels.idealNorm F.X b w') → w ∈ F.tube {R} → Desingularization.LogRegularModels.idealNorm F.X a w = Desingularization.LogRegularModels.idealNorm F.X b w →
    Desingularization.LogRegularModels.pullback F.X a R = Desingularization.LogRegularModels.pullback F.X b R
  level : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s → IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X (addIdeal a b)) R → w ∈ F.tube {R} →
    (Desingularization.LogRegularModels.pullback F.X b R ⊆ Desingularization.LogRegularModels.pullback F.X a R ↔ Desingularization.LogRegularModels.idealNorm F.X b w ≤ Desingularization.LogRegularModels.idealNorm F.X a w)
  opens : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → ∀ V ∈ [{R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R},
      {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s | IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R}, {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s | pullback F.X b R ⊆ Desingularization.LogRegularModels.pullback F.X a R}],
    Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup F.X s) ∧ F.G.IsCoveredByInvariantCharts V ∧ ⊤ ∈ V
  inter : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s V V'}, F.IsAdmissibleIdeal F.X s →
    Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup F.X s) → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsOpenSubspace V' (Desingularization.LogRegularModels.normalizedBlowup F.X s) → F.G.IsCoveredByInvariantCharts V' →
    (Desingularization.LogRegularModels.IsOpenSubspace (V ∩ V') (Desingularization.LogRegularModels.normalizedBlowup F.X s) ∧ F.G.IsCoveredByInvariantCharts (V ∩ V')) ∧ Desingularization.LogRegularModels.IsOpenSubspace (V ∪ V') (Desingularization.LogRegularModels.normalizedBlowup F.X s) ∧ F.G.IsCoveredByInvariantCharts (V ∪ V')
  pre : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' V}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup F.X s) → F.G.IsCoveredByInvariantCharts V →
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y} (Desingularization.LogRegularModels.normalizedBlowup F.X s') ∧ F.G.IsCoveredByInvariantCharts {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s' | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates R y}

structure IdealDominationProperties : Prop where
  step : ∀ (A : LocalizedFrame k) s J, A.IsStable s → A.IsStable J → ∃ s', A.IsStable s' ∧ IsLogRefinement A.F s s' ∧
    ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s J w → IsPrincipalAtCenterOnBlowup A.F s' J w
  characterDegree : ∀ (A : LocalizedFrame k) (n : ℕ) s₀ (s : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s₀ → (∀ l, A.IsStable (s l)) →
    ∃ (s₀' : Desingularization.LogRegularModels.IdealSheaf k A.K) (s' : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s₀' ∧ IsLogRefinement A.F s₀ s₀' ∧ ∀ l, A.IsStable (s' l) ∧ IsLogRefinement A.F (s l) (s' l) ∧
      ∀ w ∈ A.F.tube A.space, A.BoundsMutually (s l) s₀ w → ∃ R, IsCenterOnNormalizedBlowup A.F (s' l) w R ∧ IsCenterOnNormalizedBlowup A.F s₀' w R
  trans : ∀ (A : LocalizedFrame k) t s J, A.IsStable t → A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm t s w → A.ModelBoundsTaylorNorm s J w → A.ModelBoundsTaylorNorm t J w
  eqv : ∀ (A : LocalizedFrame k) s s' J, A.IsStable s → A.IsStable s' → A.F.IsAdmissibleIdeal A.space J → ∀ w ∈ A.F.tube A.space, A.BoundsMutually s s' w →
    (∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w
  ops : ∀ (A : LocalizedFrame k) s a b, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space a → A.F.IsAdmissibleIdeal A.space b → ∀ w ∈ A.F.tube A.space,
    (A.ModelBoundsTaylorNorm s (mulIdeal a b) w ↔ A.ModelBoundsTaylorNorm s a w ∧ A.ModelBoundsTaylorNorm s b w) ∧ (A.ModelBoundsTaylorNorm s a w → A.ModelBoundsTaylorNorm s b w → A.ModelBoundsTaylorNorm s (addIdeal a b) w) ∧
    (∀ n, 0 < n → (A.ModelBoundsTaylorNorm s (powIdeal a n) w ↔ A.ModelBoundsTaylorNorm s a w)) ∧ (A.ModelBoundsTaylorNorm s A.unitIdeal w ↔ IsLogRegularAtCenterOnBlowup A.F s w) ∧ (A.ModelBoundsTaylorNorm s a w → IsLogRegularAtCenterOnBlowup A.F s w) ∧
    (IsLogRegularAtCenterOnBlowup A.F s w → A.ModelBoundsTaylorNorm s s w ∧ A.ModelBoundsTaylorNorm s A.F.π w)
  gauss : ∀ (A : LocalizedFrame k) s, A.F.IsAdmissibleIdeal A.space s → ∀ w ∈ A.F.link, IsLogRegularAtCenterOnBlowup A.F s w → ∃ η ∈ A.F.link, ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (A.ModelBoundsTaylorNorm s J w ↔ A.idealNorm J η = A.idealNorm J w)
  st : ∀ (A : LocalizedFrame k), A.IsStable A.unitIdeal ∧ A.IsStable A.F.π ∧ ∀ a b, A.IsStable a → A.IsStable b → A.IsStable (mulIdeal a b) ∧ A.IsStable (addIdeal a b) ∧
    ∀ n, A.IsStable (powIdeal a n)
  up : ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
    ∀ s J, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space J → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w →
    (B.ModelBoundsTaylorNorm (pullAlong i A.space s) (pullAlong i A.space J) u ↔ A.ModelBoundsTaylorNorm s J w)

structure NormCalculus : Prop where
  taylorExpansion : TaylorMapComputesDerivNormAndBallSup k
  num : TaylorNormNumericalProperties k
  bound : LogOrderBoundedOnGoodLocus k
  ballPt : GaussPointOfBallExists k
  lb : LocalLogBlowupProperties k
  cn : CenterPrincipalityOpennessProperties k
  see : IdealDominationProperties k
end Desingularization.SemistableReduction.Cubes
