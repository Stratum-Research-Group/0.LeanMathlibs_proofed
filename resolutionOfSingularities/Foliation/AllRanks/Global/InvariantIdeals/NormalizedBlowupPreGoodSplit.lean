import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

def NormalizedBlowupPreGood : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V : Model k K) (c : IdealSheaf k K), IsOpenInVarietyWithInvertibleBoundary K W πW V →
    IsPreGood K F πW V → IsCoherentIdeal V c → IsInvariantIdeal K F πW V c →
    IsPreGood K F (pullback V πW) (normalizedBlowup V c)

def NormalizedBlowupChartGoodCover : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V : Model k K) (c : IdealSheaf k K), IsOpenInVarietyWithInvertibleBoundary K W πW V →
    IsPreGood K F πW V → IsCoherentIdeal V c → IsInvariantIdeal K F πW V c →
    ∀ (N : EtaleNeighborhood K V) (A₁ : Subalgebra k E), IsGoodAdmissibleCover K F N.etaleRing A₁ (sectionsOnPiece K πW N.piece) →
    ∀ a ∈ spanIn N.etaleRing (sectionsOnPiece K c N.piece), a ≠ 0 → ∀ g ∈ normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a, g ≠ 0 →
      IsGoodAdmissibleCover K F (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g)
        (normalizationIn (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g) (fractionFieldIn A₁)) (sectionsOnPiece K πW N.piece) ∧
      foliationLogDerivationExtensions K F (normalizationIn (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g) (fractionFieldIn A₁)) (sectionsOnPiece K πW N.piece) =
        derivationSpan (normalizationIn (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g) (fractionFieldIn A₁) : Set E)
          (foliationLogDerivationExtensions K F A₁ (sectionsOnPiece K πW N.piece))

theorem normalizedBlowupOfInvariantPreGood_of_preGood_of_chartGoodCover (hG : NormalizedBlowupPreGood.{u}) (hC : NormalizedBlowupChartGoodCover.{u}) : NormalizedBlowupOfInvariantPreGood.{u} := by
  intro k E _ _ _ _ _ _ K hK F W πW V c hset hpre hc hinv
  exact ⟨hG k E K hK F W πW V c hset hpre hc hinv, hC k E K hK F W πW V c hset hpre hc hinv⟩

end Foliation.AllRanks.Global.InvariantIdeals
