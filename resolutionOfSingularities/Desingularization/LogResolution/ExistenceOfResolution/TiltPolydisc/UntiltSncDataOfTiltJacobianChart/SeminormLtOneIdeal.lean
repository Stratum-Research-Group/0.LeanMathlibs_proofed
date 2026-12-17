import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationEqSeminorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {S' L k : Type u} [CommRing S'] [Field L] [CommRing k] [Algebra k L] (β : S' →+* L) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k L)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal (hw : w.R = ⊤) (h1 : ∀ s, w.v (β s) ≤ 1) : Ideal S' where
  carrier := {s | w.v (β s) < 1}
  add_mem' := by
    intro a b ha hb
    have top : ∀ x : L, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (w.add _ (top _) _ (top _)).trans_lt (max_lt ha hb)
  zero_mem' := by
    have top : ∀ x : L, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
    simp only [Set.mem_setOf_eq, map_zero]
    have := (w.supp 0 (top 0)).2 (fun h => h.2.1 rfl)
    rw [this]; exact one_pos
  smul_mem' := by
    intro c a ha
    have top : ∀ x : L, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    rw [w.mul _ (top _) _ (top _)]
    calc w.v (β c) * w.v (β a) ≤ 1 * w.v (β a) := mul_le_mul_of_nonneg_right (h1 c) (w.nonneg _)
      _ < 1 := by rw [one_mul]; exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal (hw : w.R = ⊤) (h1 : ∀ s, w.v (β s) ≤ 1) (s : S') :
    s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal β w hw h1 ↔ w.v (β s) < 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_seminormLtOneIdeal (hw : w.R = ⊤) (h1 : ∀ s, w.v (β s) ≤ 1) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal β w hw h1).IsPrime := by
  have top : ∀ x : L, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal, map_one, w.one]; exact lt_irrefl 1
  · intro a b hab
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal, map_mul, w.mul _ (top _) _ (top _)] at hab
    by_contra h
    push_neg at h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal] at h
    have ha : w.v (β a) = 1 := le_antisymm (h1 a) (not_lt.1 h.1)
    have hb : w.v (β b) = 1 := le_antisymm (h1 b) (not_lt.1 h.2)
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl 1 hab

end

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
  (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S']
  (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [Field LL] [Algebra B LL]
  (ψ : S' →+* B) (ιK : K →+* LL)
  (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))

include hιK in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_lift_of_seminorm (M : Submonoid ℤ) [IsLocalization M Λ] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R)
    {k : Type u} [CommRing k] [Algebra k LL] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL) (hw : w.R = ⊤)
    (hβF : ψ (C'.equation p) = 0) (hβp : algebraMap B LL (ψ (p : S')) ≠ 0)
    (h1 : ∀ s, w.v (algebraMap B LL (ψ s)) ≤ 1)
    (hπ0 : 0 < w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))))
    (hπ1 : w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))) < 1)
    (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K) (R₂ : Subalgebra Λ K) (hR₂ : R₂ ∈ W)
    (hc : ∀ f ∈ R₂, w.v (ιK f) ≤ 1 ∧ (w.v (ιK f) < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₂ f)) :
    ∃ (j₂ : S' →+* WittVector p O) (τ₂ : Fin D.n → O) (P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₂ τ₂ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₂ (C'.equation p)) ∧
      (∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (C'.equation p)) (j₂ s) < 1 ↔ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal ((algebraMap B LL).comp ψ) w hw h1) ∧
      D.IsChartLiftOf V P₂ (j₂.comp L.Φ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint W P₂ R₂ := by
  have hβF' : ((algebraMap B LL).comp ψ) (C'.equation p) = 0 := by simp [hβF]
  obtain ⟨j₂, τ₂, hl₂, hd₂, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_valuation_points V hAC hF1 D.n S' C' k LL ((algebraMap B LL).comp ψ) w hw hβF' hβp h1
    hπ0 hπ1
  obtain ⟨τ, hτ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp V L hl₂
  have hdΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((j₂.comp L.Φ) (D.C.equation p)) := by
    rw [RingHom.comp_apply, L.map_relation, map_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul V (L.v_unit.map j₂) hd₂
  have hΛ : ∀ a : Λ, (j₂.comp L.Φ) (D.algΛ a) = algebraMap Λ (WittVector p O) a := by
    intro a
    have := IsLocalization.ringHom_ext M (j := ((j₂.comp L.Φ).comp D.algΛ)) (k := algebraMap Λ (WittVector p O))
      (RingHom.ext_int _ _)
    exact congrArg (fun f => f a) this
  obtain ⟨P₂, hP₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift_of_untiltFieldIsValued V Λ K kb Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hAC D (j₂.comp L.Φ) τ hΛ hτ hdΦ
  have hall := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_eq_seminorm_of_isChartLift V D C' L ψ ιK hιK w hw j₂ hd₂ (fun s => by simpa using hj s) hCR P₂ hP₂
  refine ⟨j₂, τ₂, P₂, hl₂, hd₂, fun s => ?_, hP₂, hR₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P₂, ⟨rfl, fun _ => rfl⟩,
    fun x _ => (hall x).1, fun f hf => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_seminormLtOneIdeal, ← NNReal.coe_lt_coe, hj s, NNReal.coe_one]
  · change P₂.seminorm f ≤ 1 ∧ (P₂.seminorm f < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₂ f)
    rw [(hall f).2]
    exact hc f hf

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
