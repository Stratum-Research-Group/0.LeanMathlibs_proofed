import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AdmissibleBoundaryStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AdmissiblePullToExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing (P : UntiltPoint V k K' t) {R₁ : Subalgebra k K'} (hR₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁) : Subalgebra k K where
  carrier := {x | algebraMap K K' x ∈ P.R ∧ P.seminorm (algebraMap K K' x) ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_mul]; exact P.R.mul_mem ha hb, ?_⟩
    rw [map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P ha hb]
    exact mul_le_one₀ ha' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P _) hb'
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_add]; exact P.R.add_mem ha hb, ?_⟩
    rw [map_add]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_add_le_max (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P ha hb).trans (max_le ha' hb')
  algebraMap_mem' := by
    intro r
    have h : algebraMap K K' (algebraMap k K r) = algebraMap k K' r := (IsScalarTower.algebraMap_apply k K K' r).symm
    show algebraMap K K' (algebraMap k K r) ∈ P.R ∧ P.seminorm (algebraMap K K' (algebraMap k K r)) ≤ 1
    rw [h]
    exact ⟨hR₁.1 (R₁.algebraMap_mem r), (hR₁.2 _ (R₁.algebraMap_mem r)).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isUnitIn_of_seminorm_eq_one {P : UntiltPoint V k K' t} {R₁ : Subalgebra k K'} (hR₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁) {x : K}
    (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing P hR₁) (h1 : P.seminorm (algebraMap K K' x) = 1) : IsUnitIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing P hR₁) x := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have hx' := hx.1
  have hne : P.η ⟨_, hx'⟩ ≠ 0 := by
    intro h0
    have : P.seminorm (algebraMap K K' x) = 0 := by
      unfold UntiltPoint.seminorm; rw [dif_pos hx', h0, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl]; rfl
    rw [h1] at this; exact one_ne_zero this
  have hU : IsUnitIn P.R (algebraMap K K' x) := by
    by_contra hn; exact hne ((P.ker _).2 hn)
  have hx0 : x ≠ 0 := fun h => hU.2.1 (by rw [h, map_zero])
  refine ⟨hx, hx0, ?_, ?_⟩
  · rw [map_inv₀]; exact hU.2.2
  · rw [map_inv₀]
    have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy P hx' hU.2.2
    rw [mul_inv_cancel₀ hU.2.1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hCy, h1, one_mul] at hm
    exact hm.symm.le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isLocalSubalgebra_closedUnitBallRing {P : UntiltPoint V k K' t} {R₁ : Subalgebra k K'} (hR₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁) : IsLocalSubalgebra (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing (K := K) P hR₁) := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · right
    have h1x : (1 - x) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing P hR₁ :=
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing P hR₁).sub_mem (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing P hR₁).one_mem hx
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isUnitIn_of_seminorm_eq_one hR₁ h1x
    apply le_antisymm h1x.2
    have ha := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_add_le_max hCy P h1x.1 hx.1
    rw [← map_add, sub_add_cancel, map_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hCy] at ha
    rcases le_max_iff.1 ha with h | h
    · exact h
    · exact absurd hlt (not_lt.2 h)
  · left; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isUnitIn_of_seminorm_eq_one hR₁ hx heq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing_dominates_comapBase {P : UntiltPoint V k K' t} {R₁ : Subalgebra k K'} (hR₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁) :
    Dominates (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing (K := K) P hR₁) (comapBase (K := K) R₁) := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have hmem : ∀ x, x ∈ comapBase (K := K) R₁ ↔ algebraMap K K' x ∈ R₁ := fun x => by simp [comapBase]
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' := (hmem x).1 hx
    exact ⟨hR₁.1 hx', (hR₁.2 _ hx').1⟩
  · rintro x ⟨hx, hnu⟩
    have hx' := (hmem x).1 hx
    refine ⟨⟨hR₁.1 hx', (hR₁.2 _ hx').1⟩, ?_⟩
    rintro ⟨hxb, hx0, hib⟩
    apply hnu
    have hv1 : P.seminorm (algebraMap K K' x) = 1 := by
      have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy P hxb.1 hib.1
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hCy] at hm
      have a1 := hxb.2
      have a2 := hib.2
      have n1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P (algebraMap K K' x)
      have n2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P (algebraMap K K' x⁻¹)
      nlinarith
    have hU : IsUnitIn R₁ (algebraMap K K' x) := by
      by_contra hn
      have := ((hR₁.2 _ hx').2).2 hn
      rw [hv1] at this; exact lt_irrefl _ this
    refine ⟨hx, hx0, ?_⟩
    rw [hmem, map_inv₀]; exact hU.2.2

variable [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.mem_spec_of_isCenter_of_dominates [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {A : Subalgebra k K} (hAX : spec A ⊆ X) {P : UntiltPoint V k K' t}
    (hA : ∀ a ∈ A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1)
    {R₁ : Subalgebra k K'} (hR₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X)
    (hd : Dominates (comapBase (K := K) R₁) R₀) : R₀ ∈ spec A := by
  have hloc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isLocalSubalgebra_closedUnitBallRing (K := K) hR₁
  have hle : A ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing P hR₁ := fun a ha => hA a ha
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre hloc hle
  have hd₀ : Dominates (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing P hR₁) R₀ :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing_dominates_comapBase hR₁) hd
  have := hVr.dom_eq hX hR₀ (hAX hR₂) hloc hd₀ hd₂
  rw [this]; exact hR₂

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
