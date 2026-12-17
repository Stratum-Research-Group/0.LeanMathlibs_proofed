import Foliation.AllRanks.Global.Stages.ResolutionInCharts
import Foliation.AllRanks.Global.Stages.StageDataStep
import Foliation.AllRanks.Global.Stages.ValuationExtensionStatement
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

@[reducible] def algebraOfLe {A B : Subalgebra k E} (h : A ≤ B) : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra

structure PresentationSystem (CS : ChartSystem k E K) (ρ n : ℕ) where
  base_le : ∀ c, CS.admissibleCover c ≤ CS.chart c
  δ : (c : CS.ι) → Fin ρ → IntDerivation (CS.admissibleCover c)
  structConst : (c : CS.ι) → Fin ρ → Fin ρ → Fin ρ → CS.admissibleCover c
  logIdeal : (c : CS.ι) → Ideal (CS.admissibleCover c)
  generators : (c : CS.ι) → Fin n → CS.chart c
  polyAction : (c : CS.ι) → Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) (CS.admissibleCover c))

def PresentationSystem.IsPresentation {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) : Prop :=
  ∀ c, (letI := algebraOfLe (P.base_le c); IsLogDerivationPair (P.δ c) (P.structConst c) (P.logIdeal c) (P.generators c)) ∧ IsPresentationAction (P.δ c) (P.polyAction c) ∧
    Subtype.val '' (P.logIdeal c : Set (CS.admissibleCover c)) = idealOnChart K X π (CS.admissibleCover c) ∧
    ∃ θ : Fin ρ → Derivation k E E, (∀ a, θ a ∈ foliationLogTangent K F X π (CS.admissibleCover c)) ∧
      (∀ a (x : CS.admissibleCover c), ((P.δ c a x : CS.admissibleCover c) : E) = θ a (x : E)) ∧
      ∀ θ' ∈ foliationLogTangent K F X π (CS.admissibleCover c), ∃ f : Fin ρ → CS.admissibleCover c, ∀ x ∈ CS.admissibleCover c, θ' x = ∑ a, (f a : E) * θ a x

structure StageSystem (CS : ChartSystem k E K) (n : ℕ) where
  ι : Type
  [fin : Fintype ι]
  pair : ι → CS.ι
  datum : (a : ι) → StageDatum E (CS.admissibleCover (pair a)) n

attribute [instance] StageSystem.fin

def StageSystem.chart {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (a : sys.ι) : Subalgebra k E :=
  normE (Algebra.adjoin k (Set.range (sys.datum a).π))

def StageSystem.charts {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) : ChartFamily k E :=
  ⟨sys.ι, sys.chart K⟩

def StageSystem.pointedDatum {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (a : sys.ι) (τ : E →+* E)
    (B'' : Subalgebra k E) (h : ∀ m, τ ((sys.datum a).π m) ∈ B'') (Q'' : Ideal B'') [Q''.IsPrime] :
    PointedDatum (Localization.AtPrime Q'') :=
  ⟨(sys.datum a).M, (sys.datum a).Δ, n,
    (algebraMap B'' (Localization.AtPrime Q'')).comp ((τ.comp (sys.datum a).π).codRestrict B'' h)⟩

def fibreProductNormalization (B B' : Subalgebra k E) (σ : E ≃ₐ[K] E) : Subalgebra k E :=
  normE (Algebra.adjoin k ((B : Set E) ∪ autImage K σ B'))

def StageSystem.IsStageSystem {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (Yi : Model k K) (sys : StageSystem K CS n) : Prop :=
  (∀ a, letI := algebraOfLe (P.base_le (sys.pair a));
    (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom) ∧
  CoversCoarse K Yi (sys.charts K) ∧
  (∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → PrimeOffZ K X π (sys.chart K a) Q →
    EtaleOverCoarseAt K Yi (sys.chart K a) (idealSet Q)) ∧
  (∀ a a' (Q : Ideal (sys.chart K a)) (Q' : Ideal (sys.chart K a')), Q.IsPrime → Q'.IsPrime → ∀ R ∈ Yi,
    LiesOverPoint K (sys.chart K a) Q R → LiesOverPoint K (sys.chart K a') Q' R →
    ∃ σ : E ≃ₐ[K] E, ∃ P'' : Ideal (fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ), P''.IsPrime ∧
      idealSet P'' ∩ (sys.chart K a : Set E) = idealSet Q ∧
      idealSet P'' ∩ (autImage K σ (sys.chart K a') : Set E) = σ '' idealSet Q') ∧
  (∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ)), P''.IsPrime →
    IsEtaleOverAt (sys.chart K a) (fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ) (idealSet P'') ∧
    IsEtaleOverAt (autImage K σ (sys.chart K a')) (fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ) (idealSet P'') ∧
    ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', ∃ hQ : Q''.IsPrime,
      fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ ≤ B'' ∧ IsNormalDomE B'' ∧
      idealSet Q'' ∩ (fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ : Set E) = idealSet P'' ∧
      IsEtaleOverAt (sys.chart K a) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (sys.chart K a')) B'' (idealSet Q'') ∧
      ∃ (h : ∀ m, (RingHom.id E) ((sys.datum a).π m) ∈ B'')
        (h' : ∀ m, (σ.toAlgHom.toRingHom) ((sys.datum a').π m) ∈ B''),
        letI := hQ; MoveZigzag (sys.pointedDatum K a (RingHom.id E) B'' h Q'') (sys.pointedDatum K a' σ.toAlgHom.toRingHom B'' h' Q'')) ∧
  (∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (sys.chart K a) Q R →
    ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (sys.chart K a : Set E))), M.IsMaximal ∧
      locE (sys.chart K a) Q = locE (integralClosureIn K R (IntermediateField.adjoin k (sys.chart K a : Set E))) M) ∧
  (∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → PrimeOffZ K X π (sys.chart K a) Q →
    ∀ q : Ideal (sys.datum a).M, (∀ m, m ∈ q ↔ (sys.datum a).π m ∈ idealSet Q) → IsFinishedValue n ((sys.datum a).Δ.invariantAt q)) ∧
  (∀ a (q : Ideal (sys.datum a).M), q.IsPrime → RingHom.ker (sys.datum a).π ≤ q →
    (∃ Q0 : Ideal (CS.chart (sys.pair a)), Q0.IsPrime ∧ IsEtaleOverAt (CS.admissibleCover (sys.pair a)) (CS.chart (sys.pair a)) (idealSet Q0) ∧
      letI := algebraOfLe (P.base_le (sys.pair a));
      ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a)),
        (sys.datum a).σ0 f ∈ q ↔ ((MvPolynomial.aeval (P.generators (sys.pair a)) f : CS.chart (sys.pair a)) : E) ∈ idealSet Q0) →
    IsFinishedValue n ((sys.datum a).Δ.invariantAt q)) ∧
  (∀ a, ∀ θ ∈ foliationLogTangent K F X π (CS.chart (sys.pair a)), ∃ Th : Fin (sys.datum a).Δ.rank → (sys.datum a).M,
    (∀ m, (sys.datum a).π ((sys.datum a).Δ.action Th m) = θ ((sys.datum a).π m)) ∧
    ∀ f ∈ (sys.datum a).Δ.ideal, (sys.datum a).Δ.action Th f ∈ (sys.datum a).Δ.ideal) ∧
  ∀ a (K' : IntermediateField k E) (s : Finset E), (∀ x ∈ s, IsAlgebraic (InvariantIdeals.fractionFieldIn (sys.chart K a)) x) →
    K' = IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn (sys.chart K a) : Set E) ∪ (s : Set E)) →
    ∀ μ : AddValuation K' (WithTop ℤ),
      InvariantIdeals.IsDivisorialCenteredOver K' (sys.chart K a) (idealOnChart K X π (sys.chart K a)) μ →
      ∀ θ ∈ InvariantIdeals.foliationValuationLattice K F K' μ, ∃ (L : ℕ) (Y : Fin L → Fin (sys.datum a).Δ.rank → (sys.datum a).M) (c : Fin L → E),
        (∀ l, c l ∈ InvariantIdeals.valuationRingIn K' μ) ∧
        ∀ m, θ ((sys.datum a).π m) = ∑ l, c l * (sys.datum a).π ((sys.datum a).Δ.action (Y l) m)

def StageSystem.IsMaxValue {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ) : Prop :=
  (∃ a, ∃ q : Ideal (sys.datum a).M, q.IsPrime ∧ RingHom.ker (sys.datum a).π ≤ q ∧ (sys.datum a).Δ.invariantAt q = v) ∧
  ∀ a, ∀ q : Ideal (sys.datum a).M, q.IsPrime → RingHom.ker (sys.datum a).π ≤ q → InvariantLexLe ((sys.datum a).Δ.invariantAt q) v

def StageSystem.AllValuesLt {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ) : Prop :=
  ∀ a, ∀ q : Ideal (sys.datum a).M, q.IsPrime → RingHom.ker (sys.datum a).π ≤ q → InvariantLexLt ((sys.datum a).Δ.invariantAt q) v

def StageSystem.AllFinished {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) : Prop :=
  ∀ a, ∀ q : Ideal (sys.datum a).M, q.IsPrime → RingHom.ker (sys.datum a).π ≤ q → IsFinishedValue n ((sys.datum a).Δ.invariantAt q)

def StageSystem.IsInitial {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) : Prop :=
  (∀ a, sys.chart K a = CS.chart (sys.pair a)) ∧ Function.Surjective sys.pair

def InitialStageSystemExists (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∃ sys : StageSystem K CS n, sys.IsStageSystem K P F X π Y ∧ sys.IsInitial K

def StageStepConclusion {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K)
    (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ)
    (c : IdealSheaf k K) (sys' : StageSystem K CS n) : Prop :=
  IsIdealSheaf K (sys.charts K) j ∧
  (∃ w N : ℕ, 1 ≤ w ∧ 1 ≤ N ∧ e = w * N ∧
    ∀ a, ∃ Js : ℚ → Ideal (sys.datum a).M, IsReesFiltration Js ∧
      (∀ P' : Ideal (sys.datum a).M, P'.IsPrime → ¬ ((sys.datum a).Δ.ideal ≤ P' ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt P')) →
        ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v → FiltrationEqAt P' Js ((sys.datum a).Δ.terminalReesAt P')) ∧
        (¬ ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js)) ∧
      j (sys.chart K a) = spanIn (sys.chart K a) ((sys.datum a).π '' (Js N : Set (sys.datum a).M))) ∧
  IsRootStep K (sys.charts K) (sys'.charts K) j e ∧
  IsCoherentIdeal Yi c ∧ 0 < N' ∧
  (∀ B, IsEtaleChart K (sys.charts K) B → IsSystemChart K (sys.charts K) B →
    integralClosureIdeal B (idealOnChart K Yi c B) ∩ (B : Set E) =
      integralClosureIdeal B (((Submodule.span B (j B)) ^ N' : Submodule B E) : Set E) ∩ (B : Set E)) ∧
  (∀ R ∈ Yi, ((1 : K) ∉ c R ↔ ∃ a, ∃ Q : Ideal (sys.chart K a), Q.IsPrime ∧
    LiesOverPoint K (sys.chart K a) Q R ∧ j (sys.chart K a) ⊆ idealSet Q)) ∧
  sys'.IsStageSystem K P F X π (normalizedBlowup Yi c) ∧ sys'.AllValuesLt K v ∧
  ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (normalizedBlowup Yi c) W

def StageStepExists (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∃ (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K) (sys' : StageSystem K CS n),
      StageStepConclusion K P F X π Yi sys v j e N' c sys'

def MaxValueExists (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ¬ sys.AllFinished K → ∃ v : List ℚ, sys.IsMaxValue K v ∧ ¬ IsFinishedValue n v

def IsStageChain {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K)
    (Y : Model k K) (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n) : Prop :=
  S.coarseSpace 0 = Y ∧ S.charts 0 = CS.toChartFamily ∧ (sys 0).IsInitial K ∧
  (∀ i ≤ S.length, (sys i).IsStageSystem K P F X π (S.coarseSpace i)) ∧ (∀ i, 1 ≤ i → i ≤ S.length → S.charts i = (sys i).charts K) ∧
  ∀ i < S.length, IsIdealSheaf K (S.charts i) (S.center i) ∧ IsRootStep K (S.charts i) (S.charts (i + 1)) (S.center i) (S.rootOrder i) ∧
    S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) ∧ ∃ v, (sys i).IsMaxValue K v ∧ ¬ IsFinishedValue n v ∧
      StageStepConclusion K P F X π (S.coarseSpace i) (sys i) v (S.center i) (S.rootOrder i) (S.integralClosureExponent i) (S.coarseIdeal i) (sys (i + 1))

def FinishedStageChainExists (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∃ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys ∧ (sys S.length).AllFinished K

def FinishedGivesGoodCover (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → (sys S.length).AllFinished K →
      LastStageGoodPointCharts K Good F X π S

def StageChainResolutionProperties (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      StagesAreNormalizedBlowups K X π S ∧ CenterOverNonEtaleLocus K X π CS S ∧ StepIsoWhereCenterUnit K S

def StageChainArbitraryEtaleCharts (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → LogTangentPreservesStages K F X π S

def PresentationSystemExists (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∃ (ρ n : ℕ) (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π

def ResolutionFromStageSteps (Good : CoverGoodness k E) : Prop :=
  PresentationSystemExists Good → FinishedStageChainExists Good → FinishedGivesGoodCover Good → StageChainResolutionProperties Good → StageChainArbitraryEtaleCharts Good → RootStackResolutionInCharts k E Good

end Foliation.AllRanks.Global.Stages

end
