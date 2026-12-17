import Foliation.AllRanks.Global.Stages.ValuativeLiftOfPieces

noncomputable section

namespace Foliation.AllRanks.Global.Stages.DerivationLift

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem tangentAndValuativeLift_of_pieces (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (sys' : StageSystem K CS n) (w N : ℕ) (hwN : 1 ≤ w * N)
    (hpc : ∀ a', ∃ a, sys.pair a = sys'.pair a' ∧ IsPiece K sys v w N j a (sys'.datum a')) :
    LogDerivationsLiftToDatum K F X π sys' ∧ ValuativeDerivationsGenerated K F X π sys' := by
  obtain ⟨hk, hk0, hE, hKE, hcov, -, hsys, -⟩ := hctx
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  exact ⟨tangentLiftClause_of_pieces K P F X π Yi sys sys' v w N j hsys hwN hpc,
    valuativeLiftClause_of_pieces Good K hKE P F X π V Y Yi hcov sys sys' v w N j hsys hwN hpc⟩

end Foliation.AllRanks.Global.Stages.DerivationLift

end
