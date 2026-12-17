import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

structure CommutativeAlgebraHypotheses : Prop where
  localResolutionHypotheses : CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k
  base : BirationalSubalgebras.SubalgebraSpecProperties k
  grad : BirationalSubalgebras.GradedSubalgebraProperties k
  var : BirationalSubalgebras.VarietyProperties k
  idls : BirationalSubalgebras.IdealSheafProperties k
  icl : BirationalSubalgebras.IntegralClosureProperties k
  iclInv : BirationalSubalgebras.IntegralClosurePreservesInvariance k
  valTest : BirationalSubalgebras.ValuativeCriterion k
  normalizedBlowup : BirationalSubalgebras.NormalizedBlowupProperties k
  nbl2 : BirationalSubalgebras.NormalizedBlowupUniversalProperties k
  closeGen : BirationalSubalgebras.ClosureExtensionOfIdeal k
  valuation_point : BirationalSubalgebras.ValuativePointProperties k
  model : BirationalSubalgebras.ModelProperties k
  krull : BirationalSubalgebras.KrullProperty k
  tubeTopology : BirationalSubalgebras.ValuativeSpaceTopology k
  residueGradingTrdeg : ResidueGradingTrdeg k
  goodChart : BirationalSubalgebras.LogCharts.LogChartOnBasicOpen k
  chartGood : BirationalSubalgebras.LogCharts.LogChartPointHasLogCoord k
  chartSat : BirationalSubalgebras.LogCharts.LogChartSaturatedBaseChange k
  chartTaylor : BirationalSubalgebras.LogCharts.LogChartTaylorMapExistsUnique k
  monoForm : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k
  monoUnit : BirationalSubalgebras.LogCharts.TaylorMapPreservesMonomialDivisors k
  monomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k
  torusAut : BirationalSubalgebras.LogCharts.TorusActsByAlgEquiv k
  reparam : BirationalSubalgebras.LogCharts.ReparamGaussNormLE k
  taylorPt : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k
  sepBasis : BirationalSubalgebras.LogCharts.LogCoordIsPBasis k
  mLocal : BirationalSubalgebras.LogCharts.TaylorStableIdealMonomial k
  codimLEStableBlowup : CodimLEPreservedByStableBlowup k

structure FamilyProperties : Prop where
  cubeEx : ExistsCube k
  cubeProperties : CubeProperties k
  cubeGood : CubePreservesLogRegular k
  torMono : CubeWeightIdealMonomial k
  torify : WallTorification k
  quot : ExistsWallQuotient k
  locEx : ExistsLocalization k
  localizationProperties : LocalizationProperties k
  cod0 : DominatesOfCodimZero k
  ballEx : ExistsBallAppend k
  ballCod : BallAppendCodimBound k
  ballDn : BallAppendHasseNormLe k

def DerivNormAndBallSupViaTaylor : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X, ∀ R, IsCenterOnBlowup F s w R → ∀ (c : LogCoordinates R (pullback F.X F.π R))
  (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K), (∀ f, constantCoeff (τ f) = f) → IsLogTaylorTranslation c 1 τ →
  (∀ n, (∀ f ∈ pullback F.X J R, ∀ d, Finsupp.degree d ≤ n → w.v (coeff d (τ f)) ≤ maxDerivNorm F s J n w) ∧
    ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ w.v (coeff d (τ f)) = maxDerivNorm F s J n w) ∧
  ∀ r, 0 ≤ r → r ≤ 1 → (∀ f ∈ pullback F.X J R, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ ballSup F s J r w) ∧
    ∃ f ∈ pullback F.X J R, ∃ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d = ballSup F s J r w

def LogOrderNumericalProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X,
  (ModelControlsIdealAt F s J w ↔ IsLogRegularAtCenter F s w ∧ ballSup F s J 1 w ≤ idealNorm F.X J w) ∧ (IsLogRegularAtCenter F s w →
  maxDerivNorm F s J 0 w = idealNorm F.X J w ∧ 0 < idealNorm F.X J w ∧ Monotone (fun n => maxDerivNorm F s J n w) ∧
  (∀ n, maxDerivNorm F s J n w ≤ ballSup F s J 1 w) ∧ ballSup F s J 1 w ≤ 1 ∧ ballSup F s J 0 w = idealNorm F.X J w ∧
  (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, maxDerivNorm F s J n w * r ^ n ≤ ballSup F s J r w) ∧ ∃ n, maxDerivNorm F s J n w * r ^ n = ballSup F s J r w) ∧
  (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → ballSup F s J r w ≤ ballSup F s J r' w) ∧
  (∀ t, (∀ r, 0 ≤ r → r < 1 → ballSup F s J r w ≤ t) → ballSup F s J 1 w ≤ t) ∧
  ∀ g, BoundaryIdealPrincipal F → F.IsAdmissibleIdeal F.X g → IsPrincipalAtCenter F s g w → (∀ n, maxDerivNorm F s (mulIdeal J g) n w = maxDerivNorm F s J n w * idealNorm F.X g w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s (mulIdeal J g) r w = ballSup F s J r w * idealNorm F.X g w)

def LogOrderEventuallyEqBound : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (s J : IdealSheaf k K),
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → ∃ ν, ∀ w ∈ F.tube F.X, IsLogRegularAtCenter F s w → maxDerivNorm F s J ν w = ballSup F s J 1 w

def ExistsGaussPointOfBall : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (s : IdealSheaf k K),
  BoundaryIdealPrincipal F → F.IsAdmissibleIdeal F.X s → ∀ w ∈ F.tube F.X, ∀ R, IsCenterOnBlowup F s w R → IsLogRegular (pullback F.X F.π) R → ∀ r, 0 ≤ r → r ≤ 1 →
  ∃ η ∈ F.tube F.X, ∃ R', IsCenterOnBlowup F s η R' ∧ R ≤ R' ∧ IsLogRegular (pullback F.X F.π) R' ∧ (r < 1 → R' = R) ∧
    (∀ m ∈ monomials (pullback F.X F.π) R, η.v m = w.v m) ∧ ∀ J, F.IsAdmissibleIdeal F.X J → idealNorm F.X J η = ballSup F s J r w ∧
      ∀ r', 0 ≤ r' → r' ≤ 1 → ballSup F s J r' η = ballSup F s J (max r r') w

structure LogBlowupProperties : Prop where
  refl : ∀ {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R}, BirationalSubalgebras.IsPoint R → IsLogBlowupPoint π R R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s R S T}, BoundaryIdealPrincipal F → F.IsAdmissibleIdeal F.X s →
    R ∈ normalizedBlowup F.X s → IsLogRegular (pullback F.X F.π) R → IsLogBlowupPoint (pullback F.X F.π) R S → IsLogBlowupPoint (pullback F.X F.π) S T → IsLogBlowupPoint (pullback F.X F.π) R T
  good : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' w R S}, BoundaryIdealPrincipal F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → w ∈ F.tube F.X → IsCenterOnBlowup F s w R → IsCenterOnBlowup F s' w S → IsLogRegular (pullback F.X F.π) R → IsLogBlowupPoint (pullback F.X F.π) R S →
    IsLogRegular (pullback F.X F.π) S ∧ SeeEachOther F s s' w ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxDerivNorm F s' J n w = maxDerivNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s' J r w = ballSup F s J r w
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' w R S} {T : Set K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → w ∈ F.tube F.X → IsCenterOnBlowup F s w R → IsCenterOnBlowup F s' w S → Dominates S R → T ⊆ monomials (pullback F.X F.π) R →
    integralClosureIdeal R (pullback F.X s' R) = integralClosureIdeal R T → IsLogBlowupPoint (pullback F.X F.π) R S
  base : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' W w y y' x x'}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → F.IsAdmissibleIdeal F.X W → w ∈ F.tube F.X → IsCenterOnBlowup F s w y → IsCenterOnBlowup F s' w y' → IsCenterOnBlowup F W w x → IsCenterOnBlowup F (mulIdeal W s') w x' →
    IsLogBlowupPoint (pullback F.X F.π) y y' → Dominates x y → IsLogBlowupPoint (pullback F.X F.π) x x'

structure CenterAndPrincipalityProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s w}, F.IsAdmissibleIdeal F.X s → w ∈ F.tube F.X →
    ∃! R, IsCenterOnBlowup F s w R
  dom : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' w R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    w ∈ F.tube F.X → IsCenterOnBlowup F s w R → IsCenterOnBlowup F s' w S → (Dominates S R ↔ IsPrincipalAt (pullback F.X s) S)
  pr_mul : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → (IsPrincipalAt (pullback F.X (mulIdeal a b)) R ↔ IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R)
  pr_up : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' a R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    R ∈ normalizedBlowup F.X s → S ∈ normalizedBlowup F.X s' → Dominates S R → IsPrincipalAt (pullback F.X a) R → IsPrincipalAt (pullback F.X a) S
  pr_mono : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X a) R → ∃ m ∈ monomials (pullback F.X F.π) R, pullback F.X a R = spanIn R {m} ∧
      ∀ w ∈ F.tube {R}, idealNorm F.X a w = w.v m
  pr_see : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a w}, BoundaryIdealPrincipal F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → w ∈ F.tube F.X → IsLogRegularAtCenter F s w → IsPrincipalAtCenter F s a w → ModelControlsIdealAt F s a w
  pr_of_norm : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a R} {N : ℕ} {m₁ m₂ : K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → R ∈ normalizedBlowup F.X s → 0 < N → m₁ ∈ monomials (pullback F.X F.π) R → m₂ ∈ monomials (pullback F.X F.π) R →
    (∀ w ∈ F.tube {R}, idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) → IsPrincipalAt (pullback F.X a) R
  pr_of_le : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X b) R →
    (∀ w' ∈ F.tube {R}, idealNorm F.X a w' ≤ idealNorm F.X b w') → w ∈ F.tube {R} → idealNorm F.X a w = idealNorm F.X b w →
    pullback F.X a R = pullback F.X b R
  level : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X (addIdeal a b)) R → w ∈ F.tube {R} →
    (pullback F.X b R ⊆ pullback F.X a R ↔ idealNorm F.X b w ≤ idealNorm F.X a w)
  opens : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → ∀ V ∈ [{R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R},
      {R ∈ normalizedBlowup F.X s | IsPrincipalAt (pullback F.X a) R}, {R ∈ normalizedBlowup F.X s | pullback F.X b R ⊆ pullback F.X a R}],
    IsOpenIn V (normalizedBlowup F.X s) ∧ F.G.IsCoveredByGradedCharts V ∧ ⊤ ∈ V
  inter : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s V V'}, F.IsAdmissibleIdeal F.X s →
    IsOpenIn V (normalizedBlowup F.X s) → F.G.IsCoveredByGradedCharts V → IsOpenIn V' (normalizedBlowup F.X s) → F.G.IsCoveredByGradedCharts V' →
    (IsOpenIn (V ∩ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByGradedCharts (V ∩ V')) ∧ IsOpenIn (V ∪ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByGradedCharts (V ∪ V')
  pre : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' V}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    IsOpenIn V (normalizedBlowup F.X s) → F.G.IsCoveredByGradedCharts V →
    IsOpenIn {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} (normalizedBlowup F.X s') ∧ F.G.IsCoveredByGradedCharts {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y}

structure SeeingProperties : Prop where
  step : ∀ (A : LocalizedFrame k) s J, A.IsStable s → A.IsStable J → ∃ s', A.IsStable s' ∧ IsLogRefinement A.F s s' ∧
    ∀ w ∈ A.F.tube A.space, A.IsDominatedAt s J w → IsPrincipalAtCenter A.F s' J w
  characterDegree : ∀ (A : LocalizedFrame k) (n : ℕ) s₀ (s : Fin n → IdealSheaf k A.K), A.IsStable s₀ → (∀ l, A.IsStable (s l)) →
    ∃ (s₀' : IdealSheaf k A.K) (s' : Fin n → IdealSheaf k A.K), A.IsStable s₀' ∧ IsLogRefinement A.F s₀ s₀' ∧ ∀ l, A.IsStable (s' l) ∧ IsLogRefinement A.F (s l) (s' l) ∧
      ∀ w ∈ A.F.tube A.space, A.IsEquivalentAt (s l) s₀ w → ∃ R, IsCenterOnBlowup A.F (s' l) w R ∧ IsCenterOnBlowup A.F s₀' w R
  trans : ∀ (A : LocalizedFrame k) t s J, A.IsStable t → A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, A.IsDominatedAt t s w → A.IsDominatedAt s J w → A.IsDominatedAt t J w
  eqv : ∀ (A : LocalizedFrame k) s s' J, A.IsStable s → A.IsStable s' → A.F.IsAdmissibleIdeal A.space J → ∀ w ∈ A.F.tube A.space, A.IsEquivalentAt s s' w →
    (∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w
  ops : ∀ (A : LocalizedFrame k) s a b, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space a → A.F.IsAdmissibleIdeal A.space b → ∀ w ∈ A.F.tube A.space,
    (A.IsDominatedAt s (mulIdeal a b) w ↔ A.IsDominatedAt s a w ∧ A.IsDominatedAt s b w) ∧ (A.IsDominatedAt s a w → A.IsDominatedAt s b w → A.IsDominatedAt s (addIdeal a b) w) ∧
    (∀ n, 0 < n → (A.IsDominatedAt s (powIdeal a n) w ↔ A.IsDominatedAt s a w)) ∧ (A.IsDominatedAt s A.oneIdeal w ↔ IsLogRegularAtCenter A.F s w) ∧ (A.IsDominatedAt s a w → IsLogRegularAtCenter A.F s w) ∧
    (IsLogRegularAtCenter A.F s w → A.IsDominatedAt s s w ∧ A.IsDominatedAt s A.F.π w)
  gauss : ∀ (A : LocalizedFrame k) s, A.F.IsAdmissibleIdeal A.space s → ∀ w ∈ A.F.normalizedTube, IsLogRegularAtCenter A.F s w → ∃ η ∈ A.F.normalizedTube, ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (A.IsDominatedAt s J w ↔ A.idealNorm J η = A.idealNorm J w)
  st : ∀ (A : LocalizedFrame k), A.IsStable A.oneIdeal ∧ A.IsStable A.F.π ∧ ∀ a b, A.IsStable a → A.IsStable b → A.IsStable (mulIdeal a b) ∧ A.IsStable (addIdeal a b) ∧
    ∀ n, A.IsStable (powIdeal a n)
  up : ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
    ∀ s J, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space J → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w →
    (B.IsDominatedAt (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u ↔ A.IsDominatedAt s J w)

structure OrderCalculus : Prop where
  taylor : DerivNormAndBallSupViaTaylor k
  num : LogOrderNumericalProperties k
  bound : LogOrderEventuallyEqBound k
  ballPt : ExistsGaussPointOfBall k
  lb : LogBlowupProperties k
  cn : CenterAndPrincipalityProperties k
  see : SeeingProperties k
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
