import Foliation.AllRanks.Global.Stages.GaloisOrbitProduct

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

def QuotientChartAtClosedPoints {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      ∀ x ∈ S.coarseSpace S.length, (∀ R ∈ S.coarseSpace S.length, R ≤ x → R = x) →
        ∃ Bx : Subalgebra k E, ∃ Sx : Subgroup (E ≃ₐ[K] E),
          IsEtaleChart K ((sys S.length).charts K) Bx ∧ (∀ σ ∈ Sx, autImage K σ Bx = Bx) ∧
          (∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x) ∧
          (∀ P : Ideal (fixedSubalgebra K Bx Sx), P.IsPrime → EtaleOverCoarseAt K (S.coarseSpace S.length) (fixedSubalgebra K Bx Sx) (idealSet P)) ∧
          IsAdmissibleCoverE K X π (fixedSubalgebra K Bx Sx) Bx

end Foliation.AllRanks.Global.Stages
