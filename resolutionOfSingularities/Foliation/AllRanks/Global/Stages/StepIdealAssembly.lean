import Foliation.AllRanks.Global.Stages.NextSystemAssembly
import Foliation.AllRanks.Global.Stages.CoverIntegersOnClass

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def ChartIdealFamilyClause (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ)
    (a : sys.ι) (Js : ℚ → Ideal (sys.datum a).M) : Prop :=
  IsReesFiltration Js ∧
  ∀ P' : Ideal (sys.datum a).M, P'.IsPrime → ¬ ((sys.datum a).Δ.ideal ≤ P' ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt P')) →
    ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v → FiltrationEqAt P' Js ((sys.datum a).Δ.terminalReesAt P')) ∧
    (¬ ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js)

def ChartIdealFamiliesExist (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ a, ∃ Js : ℚ → Ideal (sys.datum a).M, ChartIdealFamilyClause K sys v a Js

def ChartIdealsGlue (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (N : ℕ), 1 ≤ N → ∀ Js : (a : sys.ι) → ℚ → Ideal (sys.datum a).M, (∀ a, ChartIdealFamilyClause K sys v a (Js a)) →
    ∃ j : Subalgebra k E → Set E, IsIdealSheaf K (sys.charts K) j ∧
      ∀ a, j (sys.chart K a) = spanIn (sys.chart K a) ((sys.datum a).π '' (Js a N : Set (sys.datum a).M))

theorem stepIdealExists_of_cover (Good : CoverGoodness k E) (hCov : ExistsChartInputCover.{u}) (hJs : ChartIdealFamiliesExist Good) (hG : ChartIdealsGlue Good) :
    StepIdealExists Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW v hmax hfin
  have hw : 1 ≤ reciprocalsCommonDenominator v := le_max_left _ _
  have hN : 1 ≤ (reciprocalsCommonDenominator v).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hcov : HasChartInputCoverOnClass.{u} v (reciprocalsCommonDenominator v) (reciprocalsCommonDenominator v).factorial := fun m n0 v' he => hasChartInputCover_reciprocalsCommonDenominator_factorial_of_equivInvariantPair n0 v m v' he
  set w := reciprocalsCommonDenominator v
  set N := (reciprocalsCommonDenominator v).factorial
  choose Js hJsp using hJs hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW v hmax hfin
  obtain ⟨j, hj1, hj2⟩ := hG hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW v hmax hfin N hN Js hJsp
  exact ⟨j, w * N, hj1, w, N, hw, hN, hcov, rfl, fun a => ⟨Js a, (hJsp a).1, (hJsp a).2, hj2 a⟩⟩

theorem stageStepExists_of_inputs (Good : CoverGoodness k E) (hCov : ExistsChartInputCover.{u}) (hJs : ChartIdealFamiliesExist Good) (hG : ChartIdealsGlue Good)
    (hC : CoarseIdealExists Good) (hM : NormalizedBlowupOpenInModel.{u}) (hB : NextSystemConstructible Good) (hR : RootChartsAreEtaleCharts Good)
    (hB1 : NextChartPrimesLieOver Good) (hCZ : NextChartsEtaleOffZ Good) (hD : NextPrimesOverPointPaired Good) (hE1 : NextFibreProductEtale Good)
    (hZ : NextLocalRingsFromIntegralClosure Good) : StageStepExists Good :=
  stageStepExists_of_construction Good (stepIdealExists_of_cover Good hCov hJs hG) hC hM hB hR hB1 hCZ hD hE1 hZ

end Foliation.AllRanks.Global.Stages

end
