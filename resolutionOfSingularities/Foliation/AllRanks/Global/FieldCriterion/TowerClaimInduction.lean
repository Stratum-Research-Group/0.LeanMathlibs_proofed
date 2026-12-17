import Foliation.AllRanks.Global.FieldCriterion.ClosedPointFieldComparison

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def exceptionalListUpTo {K : IntermediateField k E} (S : Stages.ResolutionSequence k E K) (i : ℕ) : DivisorList k K :=
  ⟨i, fun j => pullback (S.coarseSpace j.val) (S.coarseIdeal j.val), fun j => S.rootOrder j.val * S.integralClosureExponent j.val⟩

def extendedListUpTo {K : IntermediateField k E} (Yq : Model k K) (Laq : DivisorList k K) (S : Stages.ResolutionSequence k E K) (i : ℕ) :
    DivisorList k K :=
  DivisorList.concat (Laq.pullback Yq) (exceptionalListUpTo S i)

theorem exceptionalListUpTo_last {K : IntermediateField k E} (S : Stages.ResolutionSequence k E K) : exceptionalListUpTo S S.length = exceptionalList S := rfl

theorem extendedListUpTo_last {K : IntermediateField k E} (Yq : Model k K) (Laq : DivisorList k K) (S : Stages.ResolutionSequence k E K) :
    extendedListUpTo Yq Laq S S.length = resolvedListOfCoveredPair Yq Laq S := rfl

def ChartFieldInKummerFieldAt {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    (ff : FrameData K F X π) (Yq : Model k K) (Laq : DivisorList k K) (S : Stages.ResolutionSequence k E K) (i : ℕ) : Prop :=
  ∀ y : Subalgebra k K, IsClosedPointIn (S.coarseSpace i) y →
  ∀ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts i) B → ∀ Q : Ideal B, Q.IsPrime → Stages.LiesOverPoint K B Q y →
  ∀ hh : Fin (extendedListUpTo Yq Laq S i).length → K, IsLocalEquationsAt (extendedListUpTo Yq Laq S i) y hh →
    ∃ N : InvariantIdeals.EtaleNeighborhood K (S.coarseSpace i), N.LiesOver y ∧
    ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧ B ≤ B'' ∧ N.etaleRing ≤ B'' ∧
      Stages.idealSet Q'' ∩ (B : Set E) = Stages.idealSet Q ∧ Stages.IsEtaleOverAt B B'' (Stages.idealSet Q'') ∧
      (∀ b : K, b ∈ N.piece → ((b : E) ∈ Stages.idealSet Q'' ↔ b ∈ nonUnits y)) ∧
      InvariantIdeals.fractionFieldIn B ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff (extendedListUpTo Yq Laq S i) hh

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def ChartFieldInKummerFieldBase : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S → ChartFieldInKummerFieldAt ff Yq Laq S 0

def ChartFieldInKummerFieldStep : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S →
    ∀ i < S.length, ChartFieldInKummerFieldAt ff Yq Laq S i → ChartFieldInKummerFieldAt ff Yq Laq S (i + 1)

theorem chartFieldInKummerFieldAt_of_base_step (h0 : ChartFieldInKummerFieldBase K F X π) (hs : ChartFieldInKummerFieldStep K F X π) (hS : FoliationSetting K F X π)
    (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K) (CS : Stages.ChartSystem k E K)
    (hL : IsFrameList ff Yq Laq) (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS)
    (hKC : IsKummerChartsOf K F X π ff Yq Laq CS) (S : Stages.ResolutionSequence k E K) (hR : IsResolutionOutput K F X π Yq CS S) :
    ∀ i ≤ S.length, ChartFieldInKummerFieldAt ff Yq Laq S i := by
  intro i
  induction i with
  | zero => intro _; exact h0 hS ff V Yq Laq CS hL hCP hKC S hR
  | succ n ih =>
    intro hn
    exact hs hS ff V Yq Laq CS hL hCP hKC S hR n (by omega) (ih (by omega))

theorem chartFieldKummerForm_of_chartFieldClaim (h0 : ChartFieldInKummerFieldBase K F X π) (hs : ChartFieldInKummerFieldStep K F X π) : ChartFieldKummerForm K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR x hx B hB Q hQ hlo hh hhh
  exact chartFieldInKummerFieldAt_of_base_step K F X π h0 hs hS ff V Yq Laq CS hL hCP hKC S hR S.length le_rfl x hx B hB Q hQ hlo hh hhh

end Foliation.AllRanks.Global.FieldCriterion
