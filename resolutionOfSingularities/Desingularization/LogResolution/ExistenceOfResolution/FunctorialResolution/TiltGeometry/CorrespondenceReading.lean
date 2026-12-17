import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.DeformationReading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.TeichmullerQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.UniformizerSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceOnNaturalCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceReading
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.correspondenceReading : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltReadingCorrespondence.{u} p := by
  intro sB Bs s X ρ D O _ _ _ Vp _hAC _hSF τb β τb'' hrd _hβ hTP j hj hcorr J hJ hJd j' himg
  obtain ⟨⟨τ₀, hl⟩, hd⟩ := hj
  have hJι : ∀ z, J (D.deformation.ι₁ z) = j z := fun z => RingHom.congr_fun hJ.1 z
  have hxd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmuller_tiltUniformizer_dvd Vp D.chart.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) τ₀ hl hd hcorr
  have hTPb := hTP
  have hrd0 := hrd
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.tiltUniformizer_associated_of_tiltRead hrd
  obtain ⟨EV, hEVs, hEVb, hEVt, hEVu⟩ := hrd
  have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.uniformizer_sub_mem_span D j J (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) hJ.1 hxd
  obtain ⟨ξ2, hξ2⟩ : ∃ ξ2, ξ2 = J D.deformation.FFn := ⟨_, rfl⟩
  rw [← hξ2] at hsub
  obtain ⟨I, hIdef⟩ : ∃ I : Ideal (WittVector p O),
      I = Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)), ξ2} := ⟨_, rfl⟩
  have hϖI : WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) ∈ I :=
    hIdef ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hξ2I : ξ2 ∈ I := hIdef ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hϖle : Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))} ≤ I :=
    (Ideal.span_singleton_le_iff_mem _).2 hϖI
  have hsub1 : ξ2 - j (D.chart.C.equation p) ∈ Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))} :=
    (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right _ _)) hsub
  have hIeq : Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)), j (D.chart.C.equation p)} ≤ I := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact hϖI
    · have : j (D.chart.C.equation p) = ξ2 - (ξ2 - j (D.chart.C.equation p)) := by ring
      rw [SetLike.mem_coe, this]
      exact I.sub_mem hξ2I (hϖle hsub1)
  have hjs : ∀ z, j z - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb z) ∈ I := fun z => hIeq (hcorr.2.2 z)
  have hp : ((p : ℕ) : WittVector p O) ∈ I := by
    have h := hjs ((p : ℕ) : D.chart.S)
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb ((p : ℕ) : D.chart.S) = 0 := by
      show τb (Ideal.Quotient.mk _ _) = 0
      rw [map_natCast, map_natCast, CharP.cast_eq_zero]
    rwa [h0, WittVector.teichmuller_zero, sub_zero, map_natCast] at h
  obtain ⟨U0, hU0, hxal⟩ := hU
  obtain ⟨hspan, φ, hφ1, hφ2⟩ := himg
  have hle : Ideal.span {J D.deformation.FFn} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 (hξ2 ▸ hξ2I)
  let κ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap I hp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) hϖI
  let Ψ := (Ideal.Quotient.factor hle).comp φ
  have hΨ0 : ∀ x, Ψ x = Ideal.Quotient.factor hle (φ x) := fun x => rfl
  have hΨ1 : ∀ z : D.deformationRing, Ψ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) z)) =
      Ideal.Quotient.mk I (J z) := by
    intro z
    rw [hΨ0, hφ1, Ideal.Quotient.factor_mk]
  have hΨ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.deformation_reading D EV κ Ψ
    (by rw [hΨ1, hJι, Ideal.Quotient.eq_zero_iff_mem]; exact hϖle (Ideal.mem_span_singleton.2 hxd))
    (fun z => by rw [hΨ1, hJι, hEVs z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap_mk]; exact Ideal.Quotient.eq.2 (hjs z))
    (fun i => by rw [hΨ1, hJ.2 i, hEVb i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap_mk])
  have hIK : I ≤ Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'')), j' (D.chart.C.equation p)} := by
    rw [hIdef, Ideal.span_le]
    rintro x (hx | hx)
    · rw [hx]
      refine (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Set.mem_insert _ _)) ?_
      refine Ideal.mem_span_singleton.2 ⟨WittVector.teichmuller p (↑hU0.unit⁻¹ : O), ?_⟩
      rw [← map_mul, hxal, mul_assoc, IsUnit.mul_val_inv, mul_one]
    · rw [Set.mem_singleton_iff.1 hx]
      have h1 : ξ2 ∈ Ideal.span {j' (D.chart.C.equation p)} := by
        rw [← hspan, hξ2]
        exact Ideal.subset_span rfl
      exact Ideal.span_mono (Set.subset_insert _ _) h1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds
  refine ⟨?_, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.isTiltPoint_of_tiltRead hrd0 hTPb
  · intro i hi
    obtain ⟨w, hw, hτw, hwEV⟩ := hEVu i hi
    obtain ⟨Uw, hUw⟩ := Ideal.Quotient.mk_surjective (φ (D.deformation.u i))
    obtain ⟨-, -, -, hI4, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (D.chart.C.equation p)) hd
    have hz : j (D.chart.C.coord i) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)) ∈
        Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)),
          j (D.chart.C.equation p)} :=
      (hI4 _ _).1 (by rw [map_mul]; exact hcorr.2.1 i hi)
    obtain ⟨K, hKdef⟩ : ∃ K : Ideal (WittVector p O),
        K = Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)), ξ2} :=
      ⟨_, rfl⟩
    have hdvd : WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)) ∣
        WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) *
          WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) := by
      rw [map_mul]
      exact mul_dvd_mul_left _ (map_dvd _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.coordinate_dvd_tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) i hi))
    have hcK : WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)) ∈ K :=
      hKdef ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hξK : ξ2 ∈ K := hKdef ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hsK : Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) *
        WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))} ≤ K :=
      (Ideal.span_singleton_le_span_singleton.2 hdvd).trans
        ((Ideal.span_singleton_le_iff_mem _).2 hcK)
    have hjK : j (D.chart.C.equation p) ∈ K := by
      have : j (D.chart.C.equation p) = ξ2 - (ξ2 - j (D.chart.C.equation p)) := by ring
      rw [this]
      exact K.sub_mem hξK (hsK hsub)
    have hz' : j (D.chart.C.coord i) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)) ∈ K := by
      refine (Ideal.span_le.2 ?_) hz
      rintro x (hx | hx)
      · rw [hx]; exact hcK
      · rw [Set.mem_singleton_iff.1 hx]; exact hjK
    have h1 : j' (D.chart.C.coord i) - j (D.chart.C.coord i) * Uw ∈ Ideal.span {J D.deformation.FFn} := by
      rw [← Ideal.Quotient.eq, ← hφ2, (D.deformation.hu i hi).2, map_mul, hφ1, hJι, map_mul, hUw]
    have h2 : Uw - WittVector.teichmuller p w ∈ I := by
      rw [← Ideal.Quotient.eq, ← Ideal.Quotient.factor_mk hle, hUw, ← hΨ0, hΨ, ← hwEV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap_mk]
    have h3 : WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)) *
        (Uw - WittVector.teichmuller p w) ∈ K := by
      rw [hIdef] at h2
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h2
      rw [hKdef]
      refine Ideal.mem_span_pair.2 ⟨a, WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)) * b, ?_⟩
      rw [← hab, map_mul]
      ring
    have hτ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' (D.chart.C.coord i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i) * w := hτw
    have hmem : j' (D.chart.C.coord i) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' (D.chart.C.coord i)) ∈ K := by
      have e : j' (D.chart.C.coord i) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' (D.chart.C.coord i)) =
          (j' (D.chart.C.coord i) - j (D.chart.C.coord i) * Uw) +
          (j (D.chart.C.coord i) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i))) * Uw +
          WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)) * (Uw - WittVector.teichmuller p w) := by
        rw [hτ'', map_mul]; ring
      rw [e]
      refine K.add_mem (K.add_mem ?_ (K.mul_mem_right _ hz')) h3
      exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 (hξ2 ▸ hξK))) h1
    have hK' : K = Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (D.chart.C.coord i)),
        j' (D.chart.C.equation p)} := by
      rw [hKdef]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.span_pair_congr rfl (hξ2 ▸ hspan)
    rw [hK'] at hmem
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.untiltNorm_le_of_mem_span_pair Vp _ _ _ hmem).trans (le_of_eq ?_)
    rw [hxal, hτ'', map_mul, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.valuation_of_isUnit Vp hU0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.valuation_of_isUnit Vp hw, mul_one, mul_one]
  · intro z
    have e : Ideal.Quotient.mk I (j' z) =
        Ideal.Quotient.mk I (WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' z)) := by
      rw [← Ideal.Quotient.factor_mk hle, ← hφ2 z, ← hΨ0, hΨ, ← hEVt z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.teichmullerQuotientMap_mk]
      rfl
    exact hIK (Ideal.Quotient.eq.1 e)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceReading
