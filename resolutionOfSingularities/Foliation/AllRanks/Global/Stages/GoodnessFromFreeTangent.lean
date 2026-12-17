import Foliation.AllRanks.Global.Stages.TangentChartCombinationProved
import Foliation.AllRanks.Global.InvariantIdeals.FreeSubmoduleEquality
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverSpanTools
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.Stages.FinalStageUnderLift

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def HasFreeRankTangentSubmodule (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (C : Subalgebra k E) : Prop :=
  ∃ T₁ : Submodule C (Derivation k C C), T₁ ≤ InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C) ∧ Module.Free C T₁ ∧
    Module.Finite C T₁ ∧ Module.finrank C T₁ = Module.finrank K F ∧
    (∀ δ ∈ InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C), ∀ f (hf : f ∈ C), f ∈ idealOnChart K X π C →
      ∃ N : ℕ, (⟨f, hf⟩ : C) ^ N • δ ∈ T₁) ∧
    ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn C) (WithTop ℤ),
      InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn C) C (idealOnChart K X π C) μ →
      InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆ InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C T₁)

def FinalChartsHaveFreeTangentLocally : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K goodFnOfIsGood F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → (sys S.length).AllFinished K →
      ∀ a (Q : Ideal ((sys S.length).chart K a)), Q.IsPrime →
        ∃ g ∈ (sys S.length).chart K a, g ∉ idealSet Q ∧ HasFreeRankTangentSubmodule K F X π (awayE ((sys S.length).chart K a) g)

theorem goodFnOfIsGood_of_hasFreeRankTangentSubmodule [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (C : Subalgebra k E) (hfg : C.FG) (hIC : IsIntegrallyClosed C) (hKC : K ≤ InvariantIdeals.fractionFieldIn C)
    (hP0 : ∃ f ∈ idealOnChart K X π C, f ≠ 0) (hT : HasFreeRankTangentSubmodule K F X π C) : goodFnOfIsGood K F X π C := by
  obtain ⟨T₁, hle, hfree, hfin, hrk, hoff, hmu⟩ := hT
  have hPC : idealOnChart K X π C ⊆ C := fun x hx => hx.1
  have hht : ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn C) (WithTop ℤ), InvariantIdeals.IsHeightOneBoundaryValuation C (idealOnChart K X π C) μ →
      InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆ InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C T₁) := by
    rintro μ ⟨hdiv, Q, hQ, -, hPQ, hO⟩
    rw [InvariantIdeals.localizationAt_ideal_eq_localizationAt hQ] at hO
    refine hmu μ ⟨hdiv, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hO]; exact Presentation.le_locE C Q hx
    · exact ⟨InvariantIdeals.mem_fractionFieldIn_of_mem C (hPC hx), InvariantIdeals.pos_of_mem_prime C Q hQ μ hO ⟨x, hPC hx⟩ (hPQ x _ hx)⟩
  have heq := InvariantIdeals.freeSubmoduleEqLogDerivations' k E K hK F C (idealOnChart K X π C) hfg hIC hKC hPC hP0 T₁ hle hfree hfin hrk hoff hht
  refine ⟨?_, ?_⟩
  · show Module.Free C (InvariantIdeals.foliationLogDerivations K F C _) ∧ Module.Finite C (InvariantIdeals.foliationLogDerivations K F C _) ∧
      Module.finrank C (InvariantIdeals.foliationLogDerivations K F C _) = Module.finrank K F
    rw [← heq]; exact ⟨hfree, hfin, hrk⟩
  · intro μ hμ
    show InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆
      InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C (InvariantIdeals.foliationLogDerivations K F C _))
    rw [← heq]; exact hmu μ hμ

theorem exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {V Y : Model k K} {CS : ChartSystem k E K} {Good : CoverGoodness k E} (hcov : IsCoveredPair K Good F X π V Y CS)
    {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {S : ResolutionSequence k E K} {sys : ℕ → StageSystem K CS n}
    (hch : IsStageChain K P F X π Y S sys) : ∀ i ≤ S.length, ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (S.coarseSpace i) W := by
  intro i hi
  cases i with
  | zero => rw [hch.1]; exact hcov.2.2.2.2.1
  | succ j =>
    obtain ⟨-, -, hYs, v, -, -, hst⟩ := hch.2.2.2.2.2 j (Nat.lt_of_succ_le hi)
    obtain ⟨-, -, -, -, -, -, -, -, -, hW⟩ := hst
    rw [hYs]; exact hW

end Foliation.AllRanks.Global.Stages
