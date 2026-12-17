import Foliation.AllRanks.Global.FieldCriterion.LocalEquationsOneStageDown

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def UnitRootInCompatibleNbhd : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E → Algebra.IsAlgebraic K E →
  ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → ∀ y : Subalgebra k K, IsClosedPointIn Y y →
  ∀ (B : Subalgebra k E) (Q : Ideal B) (N : InvariantIdeals.EtaleNeighborhood K Y) (B'' : Subalgebra k E) (Q'' : Ideal B''),
    IsCompatibleEtNbhd y B Q N B'' Q'' →
  ∀ (u : K) (n : ℕ) (w : E), IsUnitIn y u → 0 < n → w ^ n = ((u : K) : E) →
    ∃ (N' : InvariantIdeals.EtaleNeighborhood K Y) (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), IsCompatibleEtNbhd y B Q N' B₃ Q₃ ∧
      InvariantIdeals.fractionFieldIn N.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing ∧ w ∈ InvariantIdeals.fractionFieldIn N'.etaleRing

theorem unitRootsInCompatibleNbhd_of_one (h1 : UnitRootInCompatibleNbhd K X π) : UnitRootsInCompatibleNbhd K X π := by
  intro hk h0 hE halg Y hY y hy B Q N B'' Q'' hc t
  induction t generalizing N B'' Q'' with
  | zero =>
    intro u n w _ _ _
    exact ⟨N, B'', Q'', hc, le_rfl, fun a => a.elim0⟩
  | succ t ih =>
    intro u n w hu hn hw
    obtain ⟨N₁, B₁, Q₁, hc₁, hN₁, hw₁⟩ := ih N B'' Q'' hc (fun a => u (Fin.castSucc a)) (fun a => n (Fin.castSucc a))
      (fun a => w (Fin.castSucc a)) (fun a => hu _) (fun a => hn _) (fun a => hw _)
    obtain ⟨N₂, B₂, Q₂, hc₂, hN₂, hw₂⟩ := h1 hk h0 hE halg Y hY y hy B Q N₁ B₁ Q₁ hc₁ (u (Fin.last t))
      (n (Fin.last t)) (w (Fin.last t)) (hu _) (hn _) (hw _)
    refine ⟨N₂, B₂, Q₂, hc₂, hN₁.trans hN₂, fun a => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) a
    · exact hw₂
    · exact hN₂ (hw₁ j)

theorem chartFieldKummerForm_of_rootOfUnit_stepInputs (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootInCompatibleNbhd K X π) (h1 : RootChartOverPreviousStage K F X π)
    (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_rootsOfUnits_stepInputs K F X π hLF (unitRootsInCompatibleNbhd_of_one K X π hAdj) h1 h3 h4

end Foliation.AllRanks.Global.FieldCriterion
