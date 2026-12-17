import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationEqSeminorm
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S']
  (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [Field LL] [Algebra B LL]
  (ψ : S' →+* B) (ιK : K →+* LL)
  (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  {k : Type u} [CommRing k] [Algebra k LL] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL) (hw : w.R = ⊤)
  (j₂ : S' →+* WittVector p O) (hd₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₂ (C'.equation p)))
  (hj : ∀ s, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (C'.equation p)) (j₂ s) : ℝ) = w.v (algebraMap B LL (ψ s)))

include hιK hd₂ hj in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_chartSubalgebra_eq_seminorm (P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (hl : D.IsChartLiftOf V P₂ (j₂.comp L.Φ)) (x : D.R) :
    (x : K) ∈ P₂.R ∧ P₂.seminorm x = w.v (ιK x) := by
  obtain ⟨h, -, -, -, hspan, heta⟩ := hl
  refine ⟨h x, ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P₂.ξ P₂.dist
  have hspan2 : Ideal.span {P₂.ξ} = Ideal.span {j₂ (C'.equation p)} := by rw [← hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.span_comp_logChartHom]
  rw [hιK x s hs.symm, ← hj]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (h x), heta x s hs, hP.2.2.2.2.2.1, hP.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V hspan2]
  rfl

include hιK hd₂ hj hw in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_eq_seminorm_of_isChartLift (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (hl : D.IsChartLiftOf V P₂ (j₂.comp L.Φ)) (x : K) :
    x ∈ P₂.R ∧ P₂.seminorm x = w.v (ιK x) := by
  have top : ∀ y : LL, y ∈ w.R := fun y => by rw [hw]; exact Algebra.mem_top
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCR.2.1 x
  obtain ⟨haP, hva⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_chartSubalgebra_eq_seminorm V D C' L ψ ιK hιK w j₂ hd₂ hj P₂ hl ⟨a, ha⟩
  obtain ⟨hbP, hvb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_chartSubalgebra_eq_seminorm V D C' L ψ ιK hιK w j₂ hd₂ hj P₂ hl ⟨b, hb⟩
  simp only at hva hvb haP hbP
  have hib : ιK b ≠ 0 := (map_ne_zero ιK).2 hb0
  have hwb : w.v (ιK b) ≠ 0 := by
    intro h0
    have := (w.supp _ (top _)).1 h0
    exact this ⟨top _, hib, top _⟩
  have hvb0 : P₂.seminorm b ≠ 0 := by rw [hvb]; exact hwb
  have hUb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P₂.R b := by
    by_contra hnu
    apply hvb0
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
    rw [dif_pos hbP, (P₂.ker ⟨_, hbP⟩).2 hnu]
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P₂.ξ P₂.dist
    rw [(hP.2.2.2.2.1 0).2 rfl]; rfl
  have hxP : a / b ∈ P₂.R := by
    rw [div_eq_mul_inv]; exact P₂.R.mul_mem haP hUb.2.2
  refine ⟨hxP, ?_⟩
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltPoint_v_mul V P₂ hxP hbP
  rw [div_mul_cancel₀ _ hb0, hva] at hm
  have hw2 := w.mul (ιK (a / b)) (top _) (ιK b) (top _)
  rw [← map_mul, div_mul_cancel₀ _ hb0] at hw2
  rw [hw2, hvb] at hm
  exact (mul_right_cancel₀ hwb hm).symm

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationEqSeminorm
