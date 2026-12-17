import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.BlowupCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.TubeMembershipOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BasePointFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading NNReal

universe u

namespace BlowupCenterChart
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tt} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupCenterChart.baseChartAdjoinVariables_le_chart (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB ≤ D.c.A := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables
  rw [Algebra.adjoin_le_iff]
  rintro x (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
    obtain ⟨a', e, -⟩ := D.hΦ ⟨a, ha⟩ s hs
    exact e ▸ a'.2
  · obtain ⟨a', e, -⟩ := D.hv i
    exact e ▸ a'.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupCenterChart.isUnitIn_or_of_isUnitIn_add_of_isLocalRing {L : Type u} [Field L] [Algebra k L] (B : Subalgebra k L) [IsLocalRing B] :
    ∀ x ∈ B, ∀ y ∈ B, IsUnitIn B (x + y) → IsUnitIn B x ∨ IsUnitIn B y := by
  intro x hx y hy h
  have h' : IsUnitIn B (((⟨x, hx⟩ : B) + ⟨y, hy⟩ : B) : L) := h
  rw [LiftSpecialization.isUnitIn_iff_isUnit] at h'
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h' with h2 | h2
  · exact Or.inl ((LiftSpecialization.isUnitIn_iff_isUnit ⟨x, hx⟩).2 h2)
  · exact Or.inr ((LiftSpecialization.isUnitIn_iff_isUnit ⟨y, hy⟩).2 h2)

end

end BlowupCenterChart

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.existsLocalCenterOfUntiltPoint (k : Type u) [CommRing k] [IsLocalRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.ExistsLocalCenterOfUntiltPoint k := by
  intro K K' _ _ _ _ _ _ _ _ p _ mt tt F₀ κ _ _ N l X' V O _ _ _ Vp hStd R D P₁ j₁ τ₁ hP hL
  have hC : UntiltFieldIsValued Vp := hStd.2.2.2.2.2
  obtain ⟨-, -, ⟨Rv, hRV, hcR⟩, -⟩ := hP
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hStd.2.2.1.2.2.2
  subst hWJ
  obtain ⟨R1, hR1, hd1⟩ := LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P₁ R1 := LiftSpecialization.isCenter_of_dominates P₁ hcR hd1
  refine ⟨R1, hR1, hc1, ?_, ?_⟩
  · intro x hx
    by_cases hu : IsUnitIn R1 x
    · exact Or.inl hu
    · right
      have hlt1 : P₁.seminorm x < 1 := (hc1.2 x hx).2.2 hu
      have h1x : (1 - x) ∈ R1 := R1.sub_mem R1.one_mem hx
      by_contra hn
      have hl2 : P₁.seminorm (1 - x) < 1 := (hc1.2 _ h1x).2.2 hn
      have h := LiftSpecialization.seminorm_add_le_max hC P₁ (hc1.1 h1x) (hc1.1 hx)
      rw [sub_add_cancel, LiftSpecialization.seminorm_one hC P₁] at h
      exact absurd h (not_le.2 (max_lt hl2 hlt1))
  · have := LiftSpecialization.isLocalRing_unitBall hC P₁
    have hdB1 : Dominates (LiftSpecialization.unitBall hC P₁) R1 := LiftSpecialization.dominates_unitBall_of_isCenter hC P₁ hc1
    obtain ⟨I, -, -, -, hXI⟩ := X'.exists_isOpenSubspace_normalizedBlowup
    obtain ⟨R0, hR0, hd0⟩ := LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hXI.1 hR1)
    have hdB0 : Dominates (LiftSpecialization.unitBall hC P₁) R0 := ⟨hd0.1.trans hdB1.1, hd0.2.trans hdB1.2⟩
    have hA0B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB ≤ LiftSpecialization.unitBall hC P₁ := fun x hx => hL.1 x (BlowupCenterChart.baseChartAdjoinVariables_le_chart D hx)
    have hcB : ∀ a ∈ D.cB.A, algebraMap K K' a ∈ LiftSpecialization.unitBall hC P₁ := fun a ha =>
      hA0B (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
    have hlocB := BlowupCenterChart.isUnitIn_or_of_isUnitIn_add_of_isLocalRing (LiftSpecialization.unitBall hC P₁)
    refine le_trans ?_ hd0.1
    obtain ⟨A', -, hA'X, Q, hQ, rfl⟩ := hR0
    have hA'B : ∀ a ∈ A', algebraMap K K' a ∈ LiftSpecialization.unitBall hC P₁ := fun a ha =>
      hdB0.1 (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))))
    have heq : localizationAt A' (BaseFractions.comapMaximalIdeal A' (LiftSpecialization.unitBall hC P₁) hA'B) =
        localizationAt D.cB.A (BaseFractions.comapMaximalIdeal D.cB.A (LiftSpecialization.unitBall hC P₁) hcB) :=
      BaseFractions.separatedDominatedUnique K F₀.X (comapBase (K := K) (LiftSpecialization.unitBall hC P₁)) _ _ F₀.var (BaseFractions.comapBase_isUnitIn_or_of_isUnitIn_add hlocB)
        (hA'X ⟨_, BaseFractions.comapMaximalIdeal_isPrime A' _ hA'B, rfl⟩) (D.cB.sub ⟨_, BaseFractions.comapMaximalIdeal_isPrime D.cB.A _ hcB, rfl⟩)
        (BaseFractions.dominates_localizationAt_comapMaximalIdeal A' _ hA'B) (BaseFractions.dominates_localizationAt_comapMaximalIdeal D.cB.A _ hcB)
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨α, hα, rfl⟩ | ⟨i, rfl⟩)
    · have h1 : α ∈ localizationAt A' (BaseFractions.comapMaximalIdeal A' (LiftSpecialization.unitBall hC P₁) hA'B) :=
        heq ▸ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt D.cB.A _ hα
      obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff (BaseFractions.comapMaximalIdeal_isPrime A' _ hA'B)).1 h1
      have hmem : ∀ y ∈ A', algebraMap K K' y ∈
          localizationAt (Algebra.adjoin k (((mapToExtensionField (K' := K') A' : Subalgebra k K') : Set K') ∪ Set.range X'.v)) Q :=
        fun y hy => Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩)))
      have hbU : IsUnitIn (LiftSpecialization.unitBall hC P₁) (algebraMap K K' b) := BaseFractions.not_mem_comapMaximalIdeal_iff.1 hb
      have hbR : IsUnitIn (localizationAt (Algebra.adjoin k (((mapToExtensionField (K' := K') A' : Subalgebra k K') : Set K') ∪ Set.range X'.v)) Q)
          (algebraMap K K' b) := by
        by_contra hn
        exact (hdB0.2 ⟨hmem b b.2, hn⟩).2 hbU
      rw [e, map_div₀, div_eq_mul_inv]
      exact mul_mem (hmem a a.2) hbR.2.2
    · exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ Q (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
