import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.GlobalBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.ChartTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.PrimesUnderOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.CentreMembership
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.mem_iff_valuation_lt_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}}
    {χ χ₄ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ₄.C)
    (ψq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ₄.S ⧸ Ideal.span {χ₄.C.equation p}))
    (hψq : ψq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ.Φ)
    (hoi : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψq)))
    (Q : Ideal χ₄.S) [hQp : Q.IsPrime] (hFQ : χ₄.C.equation p ∈ Q)
    (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (hQ : Q.comap Ψ.Φ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))
    (htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))
    (η : (χ₄.S ⧸ Ideal.span {((p : ℕ) : χ₄.S)}) →+* O) (hη : η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Ψ.Φ) = τb) :
    ∀ x, x ∈ Q ↔ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η x) < 1 := by
  set Q' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η) with hQ'
  have hQ'p : Q'.IsPrime := Ideal.comap_isPrime _ _
  have hcomp : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η (Ψ.Φ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb x := fun x => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_apply_tiltMap, hη]
  have hFQ' : χ₄.C.equation p ∈ Q' := by
    show Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η (χ₄.C.equation p)) < 1
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η (Ψ.Φ (χ.C.equation p)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η Ψ.v * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η (χ₄.C.equation p) := by
      rw [Ψ.map_relation, map_mul]
    have hv : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η Ψ.v) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.valuation_eq_one_of_isUnit Vp (Ψ.v_unit.map _)
    have h2 : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η (Ψ.Φ (χ.C.equation p))) < 1 := by
      rw [hcomp]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
      rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_natCast_p, zero_sub, Valuation.map_neg, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_monomial, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (Vp.le_one _)) htp.2
    rw [h1, map_mul, hv, one_mul] at h2
    exact h2
  have hc : Q.comap Ψ.Φ = Q'.comap Ψ.Φ := by
    rw [hQ]
    ext x
    show Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb x) < 1 ↔ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η (Ψ.Φ x)) < 1
    rw [hcomp]
  have hEq : Q = Q' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.prime_eq_of_comap_eq_of_openImmersion Ψ.Φ (χ.C.equation p) (χ₄.C.equation p) ψq hψq hoi Q Q' hFQ hFQ' hc
  intro x
  rw [hEq]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.CentreMembership
