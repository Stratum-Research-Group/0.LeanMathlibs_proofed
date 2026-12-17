import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.isUnitIn_iff_isUnit {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.isUnitIn_mono {R S : Subalgebra k K} (hRS : R ≤ S) {x : K} (h : IsUnitIn R x) : IsUnitIn S x :=
  ⟨hRS h.1, h.2.1, hRS h.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro a ha
  exact Algebra.subset_adjoin (Or.inl ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Sˣ) : S).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.eq_of_dominates_of_dominates {W : PointSpace k K} (hW : IsNormalVariety W) {S : Subalgebra k K} [IsLocalRing S] {R R' : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (d : Dominates S R) (d' : Dominates S R') : R = R' := by
  let L : LocalSubring K := ⟨S.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  have dO : Dominates O S := by
    refine ⟨fun x hx => hle hx, ?_⟩
    rintro x ⟨hxS, hxu⟩
    refine ⟨hle hxS, fun hu => hxu ?_⟩
    have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
      IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact ⟨hxS, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩
  exact hW.2 R hR R' hR' O (fun x => B.mem_or_inv_mem x) ⟨d.1.trans dO.1, d.2.trans dO.2⟩
    ⟨d'.1.trans dO.1, d'.2.trans dO.2⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mm : ℕ} {tt : Fin mm → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.seminorm_mul (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).mul x hx y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.seminorm_add_le_max (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).add x hx y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.seminorm_one (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) : P.seminorm 1 = 1 :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.seminorm_nonneg (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) (x : K) : 0 ≤ P.seminorm x :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).nonneg x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.seminorm_eq_zero_iff_not_isUnitIn (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {x : K} (hx : x ∈ P.R) :
    P.seminorm x = 0 ↔ ¬ IsUnitIn P.R x :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).supp x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.seminorm_neg (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {x : K} (hx : x ∈ P.R) : P.seminorm (-x) = P.seminorm x := by
  have hm : (-1 : K) ∈ P.R := neg_mem (one_mem _)
  have h1 : P.seminorm (-1) = 1 := by
    have e := seminorm_mul hC P hm hm
    rw [neg_one_mul, neg_neg, seminorm_one hC P] at e
    nlinarith [seminorm_nonneg hC P (-1)]
  rw [neg_eq_neg_one_mul, seminorm_mul hC P hm hx, h1, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.seminorm_inv_mul_self (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {x : K} (hx : IsUnitIn P.R x) : P.seminorm x⁻¹ * P.seminorm x = 1 := by
  rw [← seminorm_mul hC P hx.2.2 hx.1, inv_mul_cancel₀ hx.2.1, seminorm_one hC P]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.isUnitIn_support_of_seminorm_ne_zero (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {x : K} (hx : x ∈ P.R) (h : P.seminorm x ≠ 0) :
    IsUnitIn P.R x := by
  by_contra h'
  exact h ((seminorm_eq_zero_iff_not_isUnitIn hC P hx).2 h')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.unitBall (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) : Subalgebra k K where
  carrier := {x | x ∈ P.R ∧ P.seminorm x ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [seminorm_mul hC P ha hb]
    nlinarith [seminorm_nonneg hC P a, seminorm_nonneg hC P b]
  add_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨add_mem ha hb, (seminorm_add_le_max hC P ha hb).trans (max_le ha1 hb1)⟩
  algebraMap_mem' c := ⟨P.R.algebraMap_mem c, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).triv c⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.isUnitIn_unitBall_of_seminorm_eq_one (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {x : K} (hx : x ∈ P.R) (h1 : P.seminorm x = 1) :
    IsUnitIn (unitBall hC P) x := by
  have hu := isUnitIn_support_of_seminorm_ne_zero hC P hx (by rw [h1]; exact one_ne_zero)
  have := seminorm_inv_mul_self hC P hu
  rw [h1, mul_one] at this
  exact ⟨⟨hx, h1.le⟩, hu.2.1, ⟨hu.2.2, this.le⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.isLocalRing_unitBall (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) : IsLocalRing (unitBall hC P) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨hx, hx1⟩ := a.2
  rcases hx1.lt_or_eq with h | h
  · right
    have hm : (1 : K) - a ∈ P.R := sub_mem (one_mem _) hx
    have e1 : P.seminorm (1 - a) ≤ 1 := by
      have := seminorm_add_le_max hC P (one_mem _) (neg_mem hx)
      rw [← sub_eq_add_neg, seminorm_one hC P, seminorm_neg hC P hx] at this
      exact this.trans (max_le le_rfl hx1)
    have e2 : 1 ≤ P.seminorm (1 - a) := by
      have := seminorm_add_le_max hC P hm hx
      rw [sub_add_cancel, seminorm_one hC P] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · linarith
    exact (isUnitIn_iff_isUnit (1 - a)).1 (by push_cast; exact isUnitIn_unitBall_of_seminorm_eq_one hC P hm (le_antisymm e1 e2))
  · left
    exact (isUnitIn_iff_isUnit a).1 (isUnitIn_unitBall_of_seminorm_eq_one hC P hx h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.unitBall_dominates_of_isCenter (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) {R : Subalgebra k K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : Dominates (unitBall hC P) R := by
  refine ⟨fun x hx => ⟨c.1 hx, (c.2 x hx).1⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨⟨c.1 hx, (c.2 x hx).1⟩, fun hu => ?_⟩
  have hlt := (c.2 x hx).2.2 hnu
  have := seminorm_inv_mul_self hC P ⟨c.1 hx, hu.2.1, hu.2.2.1⟩
  have h2 := hu.2.2.2
  nlinarith [seminorm_nonneg hC P x, seminorm_nonneg hC P x⁻¹]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.eq_of_isCenter_of_isCenter (hC : UntiltFieldIsValued Vp) {W : PointSpace k K} (hW : IsNormalVariety W) (P : UntiltPoint Vp k K tt)
    {R R' : Subalgebra k K} (hR : R ∈ W) (hR' : R' ∈ W) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R)
    (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') : R = R' := by
  haveI := isLocalRing_unitBall hC P
  exact eq_of_dominates_of_dominates hW hR hR' (unitBall_dominates_of_isCenter hC P c) (unitBall_dominates_of_isCenter hC P c')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints.isCenter_of_dominates (P : UntiltPoint Vp k K tt) {R R₀ : Subalgebra k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R)
    (d : Dominates R R₀) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := by
  refine ⟨d.1.trans c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  exact ⟨fun h h0 => h (isUnitIn_mono d.1 h0), fun h h0 => (d.2 ⟨hf, h⟩).2 h0⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UnitBallPoints
