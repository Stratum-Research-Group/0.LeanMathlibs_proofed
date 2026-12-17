import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceOnNaturalCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.TeichmullerQuotient

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmuller_coordinate_dvd (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : S →+* O) (τ₀ : Fin n → O) (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (C.equation p))) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp C j τ)
    (i : Fin n) (hi : i ∈ C.xs) : WittVector.teichmuller p (τ (C.coord i)) ∣ j (C.coord i) := by
  obtain ⟨w, hw, hjw⟩ := hl.1 i hi
  obtain ⟨hT, hM, hA, -, -, -, -, -, -, hU, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (C.equation p)) hd
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) (j (C.coord i)) = Vp.v (τ₀ i) := by
    rw [hjw, hM, hT, hU w hw, mul_one]
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) (j (C.coord i)) ≤ Vp.v (τ (C.coord i)) := by
    have e : j (C.coord i) = (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i)))
        + WittVector.teichmuller p (τ (C.coord i)) := by ring
    rw [e]
    refine (hA _ _).trans (max_le ?_ ?_)
    · refine (hc.2.1 i hi).trans ?_
      exact mul_le_of_le_one_left zero_le (Vp.le_one _)
    · rw [hT]
  rw [h1] at h2
  obtain ⟨c, hc'⟩ := Vp.dvd_of_le _ _ h2
  refine ⟨WittVector.teichmuller p c * w, ?_⟩
  rw [hjw, hc', map_mul, mul_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmuller_tiltUniformizer_dvd (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : S →+* O) (τ₀ : Fin n → O) (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (C.equation p))) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp C j τ) :
    WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ∣ j (∏ i, C.coord i ^ C.α i) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  rw [map_prod, map_prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · exact pow_dvd_pow_of_dvd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmuller_coordinate_dvd Vp C j τ τ₀ hl hd hc i hi) _
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.coordinate_dvd_tiltUniformizer {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (i : Fin n) (hi : i ∈ C.xs) :
    τ (C.coord i) ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  refine (dvd_pow_self _ ?_).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have := C.α_pos i hi
  omega

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerToQuotient (I : Ideal (WittVector p O)) (hp : (p : WittVector p O) ∈ I) : O →+* WittVector p O ⧸ I :=
  (Ideal.Quotient.factor (Ideal.span_le.2 (Set.singleton_subset_iff.2 hp))).comp
    (WittVector.quotientPEquiv (p := p) (k := O)).symm.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerToQuotient_apply (I : Ideal (WittVector p O)) (hp : (p : WittVector p O) ∈ I) (a : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerToQuotient I hp a = Ideal.Quotient.mk I (WittVector.teichmuller p a) := by
  have e : (WittVector.quotientPEquiv (p := p) (k := O)).symm a
      = Ideal.Quotient.mk _ (WittVector.teichmuller p a) := by
    apply (WittVector.quotientPEquiv (p := p) (k := O)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (WittVector.teichmuller_coeff_zero p a).symm
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerToQuotient, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e]
  rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap (I : Ideal (WittVector p O)) (hp : (p : WittVector p O) ∈ I) (ϖ : O)
    (hϖ : WittVector.teichmuller p ϖ ∈ I) :
    O ⧸ Ideal.span {ϖ} →+* WittVector p O ⧸ I :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerToQuotient I hp) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerToQuotient_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact I.mul_mem_left _ hϖ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap_mk (I : Ideal (WittVector p O)) (hp : (p : WittVector p O) ∈ I) (ϖ : O)
    (hϖ : WittVector.teichmuller p ϖ ∈ I) (a : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap I hp ϖ hϖ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk I (WittVector.teichmuller p a) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap, Ideal.Quotient.lift_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerToQuotient_apply]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.TeichmullerQuotient
