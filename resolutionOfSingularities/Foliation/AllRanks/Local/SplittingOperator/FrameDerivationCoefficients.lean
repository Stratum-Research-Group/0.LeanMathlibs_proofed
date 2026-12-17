import Foliation.Curves.Local.ThickTowers.SplittingBySmallChart
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExistence
import Foliation.Curves.Local.ThickTowers.DerivationOrderOnFrameField
import Foliation.Curves.Local.BoundedCase.InputStatements
namespace Foliation.AllRanks.Local.SplittingOperator end Foliation.AllRanks.Local.SplittingOperator

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def _root_.Foliation.AllRanks.Local.SplittingOperator.DerivationFrameExpansion (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ D ∈ Curves.Local.Derivations.boundedDerivations k Ω,
    derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = min (⨅ l, addVal (D (F.valueCoord l) / F.valueCoord l)) (⨅ j, addVal (D (F.residueCoord j))) ∧
    ∀ (θx : Fin F.valueRank → Derivation k Ω Ω) (θt : Fin F.residueTrdeg → Derivation k Ω Ω),
      (∀ l l', θx l (F.valueCoord l') = if l = l' then F.valueCoord l else 0) → (∀ l j, θx l (F.residueCoord j) = 0) →
      (∀ j l, θt j (F.valueCoord l) = 0) → (∀ j j', θt j (F.residueCoord j') = if j = j' then 1 else 0) →
      ∀ z ∈ frameFieldAlgClosure F, D z = ∑ l, D (F.valueCoord l) / F.valueCoord l * θx l z + ∑ j, D (F.residueCoord j) * θt j z

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.derivationFrameExpansion_any (K : IntermediateField k Ω) (F : MonomialFrame K) (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) :
    derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = min (⨅ l, addVal (D (F.valueCoord l) / F.valueCoord l)) (⨅ j, addVal (D (F.residueCoord j))) ∧
    ∀ (θx : Fin F.valueRank → Derivation k Ω Ω) (θt : Fin F.residueTrdeg → Derivation k Ω Ω),
      (∀ l l', θx l (F.valueCoord l') = if l = l' then F.valueCoord l else 0) → (∀ l j, θx l (F.residueCoord j) = 0) →
      (∀ j l, θt j (F.valueCoord l) = 0) → (∀ j j', θt j (F.residueCoord j') = if j = j' then 1 else 0) →
      ∀ z ∈ frameFieldAlgClosure F, D z = ∑ l, D (F.valueCoord l) / F.valueCoord l * θx l z + ∑ j, D (F.residueCoord j) * θt j z := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_std hStd
  have hCF := chartFacts_of_std K F hStd
  have hO := omegaFacts_of_std K F hStd
  refine ⟨Foliation.Curves.Local.ThickTowers.derivationOrderOn_frameFieldAlgClosure_eq_min hStd.1.2.2 hStd.2 hO.valueGroup_facts hO.tower_basic_facts hCF.truncations_regularLocal hCF.exists_chart_meeting_requirements hCF.logDerivations_free hCF.monomial_phi_bounds hO.maxThickTower_facts D,
    fun θx θt hxx hxt htx htt => Foliation.Curves.Local.ThickTowers.derivation_eq_sum_on_frameFieldAlgClosure hStd.2 θx θt hxx hxt htx htt D⟩

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.derivationFrameExpansion (K : IntermediateField k Ω) (F : MonomialFrame K) : SplittingOperator.DerivationFrameExpansion K F :=
  fun hStd D _ => SplittingOperator.derivationFrameExpansion_any K F hStd D

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.derivationFrameExpansion_nonzeroPreserving (K : IntermediateField k Ω) (F : MonomialFrame K) (h : SplittingOperator.DerivationFrameExpansion K F) :
    Curves.Local.BoundedCase.PhiBaseFieldEqInfFrameCoeffs K F := by
  intro hStd θ hθ _ _
  rw [(h hStd θ hθ).1, iInf_sum]
  rfl

end Foliation.AllRanks.Local.GoodLocus
