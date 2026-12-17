import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfSubring
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValuationPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.TiltPointValuation
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u}
  [CommRing S'] (Φ : D.S →+* S') {B LL : Type u} [CommRing B] [Field LL] [Algebra B LL]
  (ψ : S' →+* B) (ιK : Kb →+* LL)
  (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (Φ s)))
  {k : Type u} [CommRing k] [Algebra k LL] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL) (hw : w.R = ⊤)
  (τ₂ : S' →+* O) (hj : ∀ s, (V.v (τ₂ s) : ℝ) = w.v (algebraMap B LL (ψ s)))

include hιK hj in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_residueChart (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hτ : D.IsChartTiltOf V τQ (τ₂.comp Φ)) (w' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) (hO : τQ.LiesOver w')
    (x : D.Rb) : (x : Kb) ∈ w'.R ∧ w'.v x = w.v (ιK x) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb x)
  refine ⟨hO.1 ▸ hτ.1 x, ?_⟩
  rw [hO.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τQ _ hτ x s hs, RingHom.comp_apply, hj, hιK x s hs.symm]

include hιK hj hw in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_all (hCRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hτ : D.IsChartTiltOf V τQ (τ₂.comp Φ))
    (w' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) (hO : τQ.LiesOver w') (x : Kb) : x ∈ w'.R ∧ w'.v x = w.v (ιK x) := by
  have top : ∀ y : LL, y ∈ w.R := fun y => by rw [hw]; exact Algebra.mem_top
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCRb.2.1 x
  obtain ⟨haP, hva⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_residueChart V D Φ ψ ιK hιK w τ₂ hj τQ hτ w' hO ⟨a, ha⟩
  obtain ⟨hbP, hvb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_residueChart V D Φ ψ ιK hιK w τ₂ hj τQ hτ w' hO ⟨b, hb⟩
  simp only at hva hvb haP hbP
  have hib : ιK b ≠ 0 := (map_ne_zero ιK).2 hb0
  have hwb : w.v (ιK b) ≠ 0 := by
    intro h0
    have := (w.supp _ (top _)).1 h0
    exact this ⟨top _, hib, top _⟩
  have hUb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w'.R b := by
    by_contra hnu
    exact hwb (by rw [← hvb]; exact (w'.supp _ hbP).2 hnu)
  have hxP : a / b ∈ w'.R := by
    rw [div_eq_mul_inv]; exact w'.R.mul_mem haP hUb.2.2
  refine ⟨hxP, ?_⟩
  have hm := w'.mul _ hxP _ hbP
  rw [div_mul_cancel₀ _ hb0, hva] at hm
  have hw2 := w.mul (ιK (a / b)) (top _) (ιK b) (top _)
  rw [← map_mul, div_mul_cancel₀ _ hb0] at hw2
  rw [hw2, hvb] at hm
  exact (mul_right_cancel₀ hwb hm).symm

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.TiltPointValuation
