import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.TiltValuationOfPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.TiltPointOfValuation
section
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.valuation_of_isUnit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {u : O} (hu : IsUnit u) : V.v u = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h := congrArg V.v u.mul_inv
  rw [map_mul, map_one] at h
  have h1 := V.le_one (u : O)
  have h2 := V.le_one ((u⁻¹ : Oˣ) : O)
  by_contra hne
  have hlt : V.v (u : O) < 1 := lt_of_le_of_ne h1 hne
  have hprod : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) < 1 :=
    (mul_le_of_le_one_right' h2).trans_lt hlt
  rw [h] at hprod
  exact lt_irrefl _ hprod

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.isTiltPoint_comp (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (τ₂ : S' →+* O)
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C (τ₂.comp Lb.Φ) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ₂.comp Lb.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂ * τ₂ Lb.wπ := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    have h := congrArg τ₂ Lb.hπ
    simp only [map_mul, map_prod, map_pow] at h
    simp only [RingHom.comp_apply]
    exact h
  have hw1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.valuation_of_isUnit V (Lb.wπ_unit.map τ₂)
  refine ⟨?_, ?_⟩
  · rw [e]
    exact mul_ne_zero ht.1 (Lb.wπ_unit.map τ₂).ne_zero
  · rw [e, map_mul, hw1, mul_one]
    exact ht.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.tiltPoint_of_valuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb)
    {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'} (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'))
    {LL : Type u} [Field LL] (β : S' →+* LL) (ιK : Kb →+* LL)
    (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = β (Lb.Φ s))
    {k : Type u} [CommRing k] [Algebra k LL] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL) (hw : w.R = ⊤)
    (τ₂ : S' →+* O) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂) (hv : ∀ s, (V.v (τ₂ s) : ℝ) = w.v (β s)) :
    ∃ (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (w' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb), D.IsChartTiltOf V τQ (τ₂.comp Lb.Φ) ∧ τQ.LiesOver w' ∧
      ∀ f : Kb, f ∈ w'.R ∧ w'.v f = w.v (ιK f) := by
  classical
  have top : ∀ x, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hkbτ : ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a →
      (τ₂.comp Lb.Φ) s = algebraMap kb O a := by
    intro a s hs
    obtain ⟨m, rfl⟩ := hkb a
    rw [map_natCast] at hs
    rw [map_natCast]
    have hmem : s - (m : D.S) ∈ Ideal.span {(p : D.S)} :=
      Ideal.Quotient.eq.1 (by rw [hs, map_natCast])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
    have h2 := congrArg (τ₂.comp Lb.Φ) hc
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, map_sub, map_natCast] at h2
    exact sub_eq_zero.1 h2.symm
  obtain ⟨τQ, hτQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D (τ₂.comp Lb.Φ) hkbτ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.isTiltPoint_comp V Lb τ₂ ht)
  obtain ⟨hRbR, hkb', -, hη⟩ := id hτQ
  have hlin : τQ.IsLinearOverBase := by
    intro a h
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.algkb a)
    have hx := hη (algebraMap kb D.Rb a) s (by rw [hs, D.ιkb])
    rw [← hkb' a s hs, ← hx]
    rfl
  obtain ⟨w', hw'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_liesOver_of_isLinearOverBase V τQ hlin
  have hDR : ∀ x : D.Rb, (x : Kb) ∈ w'.R ∧ w'.v x = w.v (ιK x) := by
    intro x
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb x)
    refine ⟨by rw [hw'.1]; exact hRbR x, ?_⟩
    rw [hw'.2]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
    rw [dif_pos (hRbR x), hη x s hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap, RingHom.comp_apply, hv, hιK x s hs.symm]
  have hne : ∀ y : Kb, y ≠ 0 → w.v (ιK y) ≠ 0 := fun y hy h0 =>
    ((w.supp _ (top _)).1 h0) ⟨top _, (map_ne_zero ιK).2 hy, top _⟩
  refine ⟨τQ, w', hτQ, hw', fun f => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hch.2.1 f
  obtain ⟨hbR, hbv⟩ := hDR ⟨b, hb⟩
  obtain ⟨haR, hav⟩ := hDR ⟨a, ha⟩
  have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w'.R b := by
    by_contra hU
    exact hne b hb0 (by rw [← hbv]; exact (w'.supp _ hbR).2 hU)
  have hfR : a / b ∈ w'.R := by
    rw [div_eq_mul_inv]
    exact mul_mem haR hbU.2.2
  refine ⟨hfR, ?_⟩
  have e1 : w'.v a = w'.v (a / b) * w'.v b := by
    rw [← w'.mul _ hfR _ hbR, div_mul_cancel₀ _ hb0]
  have e2 : w.v (ιK a) = w.v (ιK (a / b)) * w.v (ιK b) := by
    rw [← w.mul _ (top _) _ (top _), ← map_mul, div_mul_cancel₀ _ hb0]
  change w'.v a = w.v (ιK a) at hav
  change w'.v b = w.v (ιK b) at hbv
  rw [hav, hbv] at e1
  exact mul_right_cancel₀ (hne b hb0) (e1.symm.trans e2)

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.DistinctCenters.TiltPointOfValuation
