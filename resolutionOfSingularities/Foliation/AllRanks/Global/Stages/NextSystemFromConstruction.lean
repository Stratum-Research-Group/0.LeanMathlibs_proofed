import Foliation.AllRanks.Global.Stages.NextSystemPieceClauses
import Foliation.AllRanks.Global.Stages.DerivationLiftNextSystem
import Foliation.AllRanks.Global.Stages.ZigzagStepStatements

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

def IsNextSystemOfPieces {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) {CS : ChartSystem k E K}
    {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys sys' : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e w N : ℕ) (c : IdealSheaf k K) : Prop :=
  NextChartsAreRootCharts K sys sys' j e ∧ MembersAreStages K P sys' ∧ PointsUnderChartPrimes K (normalizedBlowup Yi c) sys' ∧
    ∀ a', ∃ a, sys.pair a = sys'.pair a' ∧ IsPiece K sys v w N j a (sys'.datum a')

def PiecesFormNextSystem {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c →
    ∀ w N : ℕ, 1 ≤ w → 1 ≤ N → HasChartInputCoverOnClass.{u} v w N → e = w * N → ChartIdealIsGluedRees K sys v j N →
    ∃ sys' : StageSystem K CS n, IsNextSystemOfPieces K P Yi sys sys' v j e w N c

theorem nextSystemConstructible_of_piecesFormNextSystem {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hS : PiecesFormNextSystem Good) (hZ : ZigzagNextStage Good) : NextSystemConstructible Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨-, w, N, hw, hN, hcov, he, hJs⟩, -⟩ := id hctx
  have hJs' : ChartIdealIsGluedRees K sys v j N := hJs
  obtain ⟨sys', hSh, hA, hB2, hP⟩ := hS K F X π V Y CS P Yi sys v j e N' c hctx w N hw hN hcov he hJs'
  have hE2 : FibreProductEtaleRefinements K sys' :=
    nextSystem_zigzagClause_of_zigzagNextStage Good hZ K F X π V Y CS P Yi sys v j e N' c hctx w N hw hN hcov he hJs' sys' hP hA
  obtain ⟨hFZ, hFin, hLt⟩ := NextSystem.drop_and_offZ_clauses_of_pieces K Good F X π V Y CS P Yi sys v j e N' c hctx w N hw hN sys' hP hA
  obtain ⟨hPin, hPg2⟩ :=
    DerivationLift.tangentAndValuativeLift_of_pieces Good K F X π V Y CS P Yi sys v j e N' c hctx sys' w N (Nat.mul_pos hw hN) hP
  exact ⟨sys', ⟨hSh, hA, hB2, hE2, hFZ, hFin, hLt⟩, hPin, hPg2⟩

end Foliation.AllRanks.Global.Stages

end
