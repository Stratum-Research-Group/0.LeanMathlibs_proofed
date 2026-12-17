import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField UntiltFieldIsValued untiltNorm)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts.v_eq_one_of_isUnit (Vp : PerfectCompleteValuation p O) {a : O} (h : IsUnit a) : Vp.v a = 1 := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : Vp.v a * Vp.v b = 1 := by rw [← map_mul, hb, map_one]
  have ha := Vp.le_one a
  have hb' := Vp.le_one b
  refine le_antisymm ha ?_
  calc (1 : ℝ≥0) = Vp.v a * Vp.v b := h1.symm
    _ ≤ Vp.v a * 1 := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = Vp.v a := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts.isUnit_of_map_sub_mem_span_of_v_sub_lt_one (Vp : PerfectCompleteValuation p O) {R : Type u} [CommRing R] (φ : R →+* O) (f : R) (hf : Vp.v (φ f) < 1)
    (hcen : ∀ m : R, ¬ IsUnit m → Vp.v (φ m) < 1) (c : R) (a a₀ : O) (h : φ c - a ∈ Ideal.span {φ f})
    (ha₀ : IsUnit a₀) (hd : Vp.v (a - a₀) < 1) : IsUnit c := by
  by_contra hc
  have h1 := hcen c hc
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h
  have e : a₀ = (φ c - y * φ f) - (a - a₀) := by rw [hy]; ring
  have h2 : Vp.v (y * φ f) < 1 := by
    rw [map_mul]
    calc Vp.v y * Vp.v (φ f) ≤ 1 * Vp.v (φ f) := mul_le_mul_of_nonneg_right (Vp.le_one y) (by positivity)
      _ = Vp.v (φ f) := one_mul _
      _ < 1 := hf
  have h3 : Vp.v (φ c - y * φ f) < 1 := lt_of_le_of_lt (Vp.v.map_sub _ _) (max_lt h1 h2)
  have h4 : Vp.v a₀ < 1 := by rw [e]; exact lt_of_le_of_lt (Vp.v.map_sub _ _) (max_lt h3 hd)
  rw [v_eq_one_of_isUnit Vp ha₀] at h4
  exact lt_irrefl _ h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts.isUnit_of_liftsAlong (Vp : PerfectCompleteValuation p O) {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] {E : Type u}
    [CommRing E] {A R : Subalgebra kb KY} (h : A ≤ R) (f : A) (w : E →+* A ⧸ Ideal.span {f}) (g : R)
    (u : E →+* R ⧸ Ideal.span {g}) (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong h f w g u) (φ : R →+* O) (hg : Vp.v (φ g) < 1)
    (hcen : ∀ m : R, ¬ IsUnit m → Vp.v (φ m) < 1) (e : E) (a a₀ : O) (ha₀ : IsUnit a₀) (hd : Vp.v (a - a₀) < 1)
    (hred : ∀ c : A, Ideal.Quotient.mk _ c = w e → φ ⟨c, h c.2⟩ - a ∈ Ideal.span {φ g}) : IsUnit (u e) := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w e)
  rw [hu e c hc]
  exact (isUnit_of_map_sub_mem_span_of_v_sub_lt_one Vp φ g hg hcen _ a a₀ (hred c hc) ha₀ hd).map _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts.le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts.seminorm_eq_one_of_isUnitIn (Q : UntiltPoint Vp k K t) (Rz : Subalgebra k K) (hz : ∀ x ∈ Rz, x ∈ Q.R ∧ Q.seminorm x ≤ 1) {y : K}
    (hy : IsUnitIn Rz y) : Q.seminorm y = 1 := by
  obtain ⟨h1, h0, h2⟩ := hy
  have hm : Q.seminorm y * Q.seminorm y⁻¹ = 1 := by
    rw [← LiftSpecialization.seminorm_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q (hz _ h1).1 (hz _ h2).1, mul_inv_cancel₀ h0,
      LiftSpecialization.seminorm_one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp)]
  have n1 := LiftSpecialization.seminorm_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q y
  have n2 := LiftSpecialization.seminorm_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q y⁻¹
  have b1 := (hz _ h1).2
  have b2 := (hz _ h2).2
  nlinarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts.seminorm_eq_one_of_mul_eq_one (Q : UntiltPoint Vp k K t) (Rz : Subalgebra k K) (hz : ∀ x ∈ Rz, x ∈ Q.R ∧ Q.seminorm x ≤ 1) {g r : K}
    (hg : g ∈ Q.R) (hg1 : Q.seminorm g ≤ 1) (hr : r ∈ Rz) (e : r * g = 1) : Q.seminorm g = 1 := by
  have hm : Q.seminorm r * Q.seminorm g = 1 := by
    rw [← LiftSpecialization.seminorm_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q (hz _ hr).1 hg, e, LiftSpecialization.seminorm_one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp)]
  have n1 := LiftSpecialization.seminorm_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q r
  have n2 := LiftSpecialization.seminorm_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q g
  have b1 := (hz _ hr).2
  nlinarith
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts.not_isUnit_constantCoeff_map_prod_of_isLift {n : ℕ} {S : Type u} [CommRing S] (Vp : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) (τ : Fin n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ) :
    ¬ IsUnit (WittVector.constantCoeff (j (∏ i, C.coord i ^ C.α i))) := by
  intro hu
  obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
  rw [hW, map_mul, show WittVector.constantCoeff (WittVector.teichmuller p (∏ i, τ i ^ C.α i)) =
    ∏ i, τ i ^ C.α i from WittVector.teichmuller_coeff_zero p _] at hu
  have h1 := v_eq_one_of_isUnit Vp (isUnit_of_mul_isUnit_left hu)
  have h2 := hL.2.2
  rw [h1] at h2
  exact lt_irrefl _ h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts
