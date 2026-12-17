import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.ClosedUnitBallRing
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.dominates_trans {L : Type u} [Field L] [Algebra k L] {A B C : Subalgebra k L} (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates A B)
    (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates B C) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates A C := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') {R₁ : Subalgebra k K'} (hR₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁) : Subalgebra k K where
  carrier := {x | algebraMap K K' x ∈ P.R ∧ P.seminorm (algebraMap K K' x) ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_mul]; exact P.R.mul_mem ha hb, ?_⟩
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P ha hb]
    exact mul_le_one₀ ha' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_nonneg P _) hb'
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_add]; exact P.R.add_mem ha hb, ?_⟩
    rw [map_add]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_add_le_max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P ha hb).trans (max_le ha' hb')
  algebraMap_mem' := by
    intro r
    have h : algebraMap K K' (algebraMap k K r) = algebraMap k K' r := (IsScalarTower.algebraMap_apply k K K' r).symm
    show algebraMap K K' (algebraMap k K r) ∈ P.R ∧ P.seminorm (algebraMap K K' (algebraMap k K r)) ≤ 1
    rw [h]
    exact ⟨hR₁.1 (R₁.algebraMap_mem r), (hR₁.2 _ (R₁.algebraMap_mem r)).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_of_seminorm_eq_one {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R₁ : Subalgebra k K'} (hR₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁) {x : K}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing P hR₁) (h1 : P.seminorm (algebraMap K K' x) = 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing P hR₁) x := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have hx' := hx.1
  have hne : P.η ⟨_, hx'⟩ ≠ 0 := by
    intro h0
    have : P.seminorm (algebraMap K K' x) = 0 := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; rw [dif_pos hx', h0, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl]; rfl
    rw [h1] at this; exact one_ne_zero this
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (algebraMap K K' x) := by
    by_contra hn; exact hne ((P.ker _).2 hn)
  have hx0 : x ≠ 0 := fun h => hU.2.1 (by rw [h, map_zero])
  refine ⟨hx, hx0, ?_, ?_⟩
  · rw [map_inv₀]; exact hU.2.2
  · rw [map_inv₀]
    have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul hCy P hx' hU.2.2
    rw [mul_inv_cancel₀ hU.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_one hCy, h1, one_mul] at hm
    exact hm.symm.le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isLocalSubalgebra_closedUnitBallRing {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R₁ : Subalgebra k K'} (hR₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing (K := K) P hR₁) := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · right
    have h1x : (1 - x) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing P hR₁ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing P hR₁).sub_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing P hR₁).one_mem hx
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_of_seminorm_eq_one hR₁ h1x
    apply le_antisymm h1x.2
    have ha := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_add_le_max hCy P h1x.1 hx.1
    rw [← map_add, sub_add_cancel, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_one hCy] at ha
    rcases le_max_iff.1 ha with h | h
    · exact h
    · exact absurd hlt (not_lt.2 h)
  · left; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_of_seminorm_eq_one hR₁ hx heq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing_dominates_comapBase {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R₁ : Subalgebra k K'} (hR₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing (K := K) P hR₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R₁) := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have hmem : ∀ x, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R₁ ↔ algebraMap K K' x ∈ R₁ := fun x => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase]
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' := (hmem x).1 hx
    exact ⟨hR₁.1 hx', (hR₁.2 _ hx').1⟩
  · rintro x ⟨hx, hnu⟩
    have hx' := (hmem x).1 hx
    refine ⟨⟨hR₁.1 hx', (hR₁.2 _ hx').1⟩, ?_⟩
    rintro ⟨hxb, hx0, hib⟩
    apply hnu
    have hv1 : P.seminorm (algebraMap K K' x) = 1 := by
      have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul hCy P hxb.1 hib.1
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_one hCy] at hm
      have a1 := hxb.2; have a2 := hib.2
      have n1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_nonneg P (algebraMap K K' x); have n2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_nonneg P (algebraMap K K' x⁻¹)
      nlinarith
    have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₁ (algebraMap K K' x) := by
      by_contra hn
      have := ((hR₁.2 _ hx').2).2 hn
      rw [hv1] at this; exact lt_irrefl _ this
    refine ⟨hx, hx0, ?_⟩
    rw [hmem, map_inv₀]; exact hU.2.2

variable [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.mem_spec_of_isCenterOf_of_dominates (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X)
    {A : Subalgebra k K} (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ X) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    (hA : ∀ a ∈ A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1)
    {R₁ : Subalgebra k K'} (hR₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R₁) R₀) : R₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := by
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isLocalSubalgebra_closedUnitBallRing (K := K) hR₁
  have hle : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing P hR₁ := fun a ha => hA a ha
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre hloc hle
  have hd₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing P hR₁) R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.dominates_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing_dominates_comapBase hR₁) hd
  have := hVr.dom_eq hX hR₀ (hAX hR₂) hloc hd₀ hd₂
  rw [this]; exact hR₂

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.ClosedUnitBallRing
