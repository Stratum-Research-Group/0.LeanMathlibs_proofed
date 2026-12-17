import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.TiltPointValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValuationPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LiftOfTiltValuation
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u}
  [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) {B LL : Type u} [CommRing B]
  [Field LL] [Algebra B LL] (ψ : S' →+* B) (ιK : Kb →+* LL)
  (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (Lb.Φ s)))

include hιK in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_lift_of_tilt_valuation (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hCRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb)
    {k : Type u} [CommRing k] [Algebra k LL] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL) (hw : w.R = ⊤)
    (hβp : ψ (p : S') = 0) (h1 : ∀ s, w.v (algebraMap B LL (ψ s)) ≤ 1)
    (hπ0 : 0 < w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))))
    (hπ1 : w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))) < 1)
    (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb Kb) (Rb : Subalgebra kb Kb) (hRb : Rb ∈ W)
    (hc : ∀ f ∈ Rb, w.v (ιK f) ≤ 1 ∧ (w.v (ιK f) < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb f)) :
    ∃ (τ₂ : S' →+* O) (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂ ∧
      (∀ s, V.v (τ₂ s) < 1 ↔ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal ((algebraMap B LL).comp ψ) w hw h1) ∧
      D.IsChartTiltOf V τQ (τ₂.comp Lb.Φ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint W τQ Rb := by
  have hβ : ((algebraMap B LL).comp ψ) (p : S') = 0 := by
    rw [RingHom.comp_apply, hβp, map_zero]
  obtain ⟨τ₂, htp, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_valuation_points V hF1 D.n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') k LL ((algebraMap B LL).comp ψ) w hw hβ h1
    hπ0 hπ1
  have hj' : ∀ s, (V.v (τ₂ s) : ℝ) = w.v (algebraMap B LL (ψ s)) := fun s => hj s
  have hkbτ : ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → (τ₂.comp Lb.Φ) s = algebraMap kb O a := by
    intro a s hs
    obtain ⟨k, rfl⟩ := hkb a
    rw [map_natCast] at hs
    rw [map_natCast]
    have : s - (k : D.S) ∈ Ideal.span {(p : D.S)} := Ideal.Quotient.eq.1 (by rw [hs, map_natCast])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
    have h2 := congrArg (τ₂.comp Lb.Φ) hc
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, map_sub, map_natCast] at h2
    exact sub_eq_zero.1 h2.symm
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (τ₂.comp Lb.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂ * τ₂ Lb.wπ := by
    have := congrArg τ₂ Lb.hπ
    simpa [map_prod, map_pow, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer] using this
  have hτw : IsUnit (τ₂ Lb.wπ) := Lb.wπ_unit.map τ₂
  have htilt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C (τ₂.comp Lb.Φ) := by
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (τ₂.comp Lb.Φ) ≠ 0 ∧ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (τ₂.comp Lb.Φ)) < 1
    rw [hx, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_eq_one_of_isUnit V hτw, mul_one]
    refine ⟨fun h0 => htp.1 ?_, htp.2⟩
    obtain ⟨u, hu⟩ := hτw
    have := congrArg (· * ((u⁻¹ : Oˣ) : O)) h0
    simpa [← hu, mul_assoc] using this
  obtain ⟨τQ, hτQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D (τ₂.comp Lb.Φ) hkbτ htilt
  obtain ⟨w', hO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_liesOver_of_isLinearOverBase V τQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.isLinearOverBase_of_isChartTiltOf V D τQ _ hτQ)
  have hall := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_all V D Lb.Φ ψ ιK hιK w hw τ₂ hj' hCRb τQ hτQ w' hO
  refine ⟨τ₂, τQ, htp, fun s => ?_, hτQ, hRb, w', hO, fun f _ => (hall f).1, fun f hf => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal, ← NNReal.coe_lt_coe, hj' s, NNReal.coe_one]; rfl
  · rw [(hall f).2]; exact hc f hf

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LiftOfTiltValuation
