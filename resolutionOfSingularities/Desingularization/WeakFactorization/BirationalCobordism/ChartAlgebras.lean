import Desingularization.WeakFactorization.BirationalCobordism.BirationalCobordisms
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def sections (V : Subalgebra k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Set K := {g | g ∈ V ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, g ∈ J R}

def IsProductOfSections (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d e : ℕ) (h : L) : Prop :=
  ∃ a : Fin d → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e ∧ ∃ g : Fin d → K, (∀ l, g l ∈ sections V (E (a l))) ∧
    (∀ l, g l ≠ 0) ∧ h = ∏ l, (i (g l) * z ^ a l)

def homogeneousSections (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) : Set L :=
  {f | ∃ e ≤ n * d, ∃ g ∈ sections V (coefficientPower E n d e), f = i g * z ^ e}

def chartAlgebra (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) (h : L) : Subalgebra k L :=
  Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((V.map i : Set L) ∪ (fun f => f / h) '' homogeneousSections i z V E n d))

def basicOpen (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (B : _root_.Desingularization.LogRegularModels.Model k L) (V : Subalgebra k K)
    (d : ℕ) (h : L) : _root_.Desingularization.LogRegularModels.Model k L :=
  {R' | R' ∈ B ∧ (∃ R ∈ _root_.Desingularization.LogRegularModels.spec V, LiesOver i R' R) ∧ Desingularization.SemistableReduction.BallPresentations.powIdeal (extendedIdeal i z Y E n) d R' = _root_.Desingularization.LogRegularModels.spanIn R' {h}}

def chartFamily (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d e : ℕ) : Set (Subalgebra k L) :=
  {A | ∃ V : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart V ∧ _root_.Desingularization.LogRegularModels.spec V ⊆ Y ∧ ∃ h, IsProductOfSections i z V E n d e h ∧ A = chartAlgebra i z V E n d h}

end

variable (k : Type u) [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

def BlowupWeightsNonempty : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D →
  ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf),
    (weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R').Nonempty

def BasicOpenChart : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D →
  ∀ V : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart V → _root_.Desingularization.LogRegularModels.spec V ⊆ Y → ∀ d e : ℕ, 0 < d → ∀ h : L,
    IsProductOfSections F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e h →
    Desingularization.LogRegularModels.IsAffineChart (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d h) ∧
    F.grading.IsInvariant (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d h) ∧
    _root_.Desingularization.LogRegularModels.spec (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d h) =
      basicOpen F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) V d h

def SlicesCoveredByCharts : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℚ, 0 < a → a < a₀ + b₀ + 1 →
  ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d → (e : ℚ) = a * d →
    ∃ charts : Set (Subalgebra k L), charts.Finite ∧
      charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e ∧
      quotientAtWeight k F Y a₀ b₀ J0 Jinf a = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A ∧
      weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)

def QuotientsAreCharts : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℚ, 0 < a → a < a₀ + b₀ + 1 →
  ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d → (e : ℚ) = a * d →
    ∀ A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e, Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A)

def HomogeneousSpansAgree : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ d e : ℕ, 0 < d →
  ∀ A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e,
  ∀ A' ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e,
  ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, R ∈ _root_.Desingularization.LogRegularModels.spec A' → ∀ m : ℤ,
    _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ A ∧ f ∈ F.homogeneousPart m} = _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ A' ∧ f ∈ F.homogeneousPart m}

def SideSliceCriterion : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℕ, 1 ≤ a → a < a₀ + b₀ + 1 →
  ∀ d e : ℕ, 0 < d → e = a * d → ∀ A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e,
  ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∀ s : ℤ, (s = 1 ∨ s = -1) →
    (R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (a + s / 2) ↔ ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∃ m : ℤ, 0 < s * m ∧ f ∈ F.homogeneousPart m)

def ChartsHaveHomogeneousUnit : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ i : ℕ, i < a₀ + b₀ + 1 →
  ∀ d e : ℕ, 0 < d → (e : ℚ) = (i + 1 / 2) * d →
  ∀ A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e,
    ∃ u ∈ A, u ≠ 0 ∧ u⁻¹ ∈ A ∧ ∃ m : ℤ, m ≠ 0 ∧ u ∈ F.homogeneousPart m

def EndsOfCobordism : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d → 0 < d →
  ((e : ℚ) = (1 / 2) * d → weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = _root_.Desingularization.LogRegularModels.normalizedBlowup Y I) ∧
  ((e : ℚ) = (a₀ + b₀ + 1 - 1 / 2) * d → weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = Y) ∧
  (∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (1 / 2), (1 : L) ∈ D R) ∧
  (∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (a₀ + b₀ + 1 - 1 / 2), (1 : L) ∈ D R)

def WeightedPowersCoherentOffBoundary : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ d e : ℕ, 0 < d → e ≤ (a₀ + b₀ + 1) * d →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) ∧
  Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem Y I (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)

def UnitOffBoundary : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℚ, 0 < a → a < a₀ + b₀ + 1 →
  ∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf a, (1 : L) ∈ F.pullbackIdeal Y I R → (1 : L) ∈ D R ∧ ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t

def QuotientSaturated : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ d e : ℕ, 0 < d →
  ∀ A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e,
  ∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf ((e : ℚ) / d), F.degreeZero A ≤ F.degreeZero R → R ∈ _root_.Desingularization.LogRegularModels.spec A

def FreeWhereBoundaryTrivial : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℚ, 0 < a → a < a₀ + b₀ + 1 →
  ∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf a, (1 : L) ∈ D R → ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t

def SideQuotientsAreBlowups : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℕ, 1 ≤ a → a < a₀ + b₀ + 1 → ∀ d e : ℕ, 0 < d →
  e = a * d → ∀ charts : Set (Subalgebra k L), charts.Finite →
  charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e →
  quotientAtWeight k F Y a₀ b₀ J0 Jinf a = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A →
  weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) →
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ Nw : ℕ, 0 < Nw → N₀ ∣ Nw → ∃ d₁ : ℕ, 0 < d₁ ∧ ∀ d' e' : ℕ, d₁ ∣ d' → 0 < d' →
    ((e' : ℚ) = (a + 1 / 2) * d' →
      weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d' e' =
        _root_.Desingularization.LogRegularModels.normalizedBlowup (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) (weightIdeal F charts Nw)) ∧
    ((e' : ℚ) = (a - 1 / 2) * d' →
      weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d' e' =
        _root_.Desingularization.LogRegularModels.normalizedBlowup (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) (weightIdeal F charts (-(Nw : ℤ))))

def DegreeIdealsNonzero : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℕ, 1 ≤ a → a < a₀ + b₀ + 1 → ∀ d e : ℕ, 0 < d →
  e = a * d → ∀ charts : Set (Subalgebra k L),
  charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e →
  weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) →
  ∀ l : ℤ, ∀ R0 ∈ weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e, ∃ f ∈ weightIdeal F charts l R0, f ≠ 0

def QuotientIndependentOfDegree : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℚ, 0 < a → a < a₀ + b₀ + 1 →
  ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e d' e' : ℕ, d₀ ∣ d → d₀ ∣ d' → 0 < d → 0 < d' → (e : ℚ) = a * d → (e' : ℚ) = a * d' →
    weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d' e'

def SlicesNonempty : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℚ, 0 < a → a < a₀ + b₀ + 1 →
  (quotientAtWeight k F Y a₀ b₀ J0 Jinf a).Nonempty

def DegreeIdealsTrivialOffBoundary : Prop := CobordismConditions k F Y I a₀ b₀ J0 Jinf D → ∀ a : ℕ, 1 ≤ a → a < a₀ + b₀ + 1 → ∀ d e : ℕ, 0 < d →
  e = a * d → ∀ charts : Set (Subalgebra k L),
  charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e →
  weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) →
  ∀ l : ℤ, ∀ R0 ∈ weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R0 →
    (1 : K) ∈ weightIdeal F charts l R0

end

def ChartUnionIsVariety : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (X W : _root_.Desingularization.LogRegularModels.Model k K) (s : Set (Subalgebra k K)),
  _root_.Desingularization.LogRegularModels.IsNormalVariety X → s.Finite → s.Nonempty → (∀ A ∈ s, Desingularization.LogRegularModels.IsAffineChart A) → W = ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A → W ⊆ X → _root_.Desingularization.LogRegularModels.IsNormalVariety W

def AllCobordismSteps : Prop := ∀ [PerfectField k] (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L),
  BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D ∧ BasicOpenChart k F Y I a₀ b₀ J0 Jinf D ∧ SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D ∧
  QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D ∧ HomogeneousSpansAgree k F Y I a₀ b₀ J0 Jinf D ∧ SideSliceCriterion k F Y I a₀ b₀ J0 Jinf D ∧
  ChartsHaveHomogeneousUnit k F Y I a₀ b₀ J0 Jinf D ∧ EndsOfCobordism k F Y I a₀ b₀ J0 Jinf D ∧ WeightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D ∧
  UnitOffBoundary k F Y I a₀ b₀ J0 Jinf D ∧ QuotientSaturated k F Y I a₀ b₀ J0 Jinf D ∧ FreeWhereBoundaryTrivial k F Y I a₀ b₀ J0 Jinf D ∧
  SideQuotientsAreBlowups k F Y I a₀ b₀ J0 Jinf D ∧ DegreeIdealsNonzero k F Y I a₀ b₀ J0 Jinf D ∧ QuotientIndependentOfDegree k F Y I a₀ b₀ J0 Jinf D ∧
  SlicesNonempty k F Y I a₀ b₀ J0 Jinf D ∧ DegreeIdealsTrivialOffBoundary k F Y I a₀ b₀ J0 Jinf D

def LinksFromSteps : Prop := AllCobordismSteps k → LinksBetweenChambers k

theorem exists_birationalLinks_of_allCobordismSteps (h : AllCobordismSteps k) (hZ : LinksFromSteps k) : LinksBetweenChambers k := by
  exact hZ h

end Desingularization.WeakFactorization.BirationalCobordism
