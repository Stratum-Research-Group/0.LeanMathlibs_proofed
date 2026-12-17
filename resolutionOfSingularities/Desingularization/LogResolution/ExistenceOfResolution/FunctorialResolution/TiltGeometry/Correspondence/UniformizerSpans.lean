import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.TeichmullerQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.UniformizerSpans
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.baseMonomialPow_eq (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p D.baseLift Bs.N = ((∏ k, D.chart.C.coord k ^ D.chart.C.α k) * D.baseLift.L.wπ) ^ Bs.N := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow, ← D.baseLift.L.hπ, ← map_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [mul_comm, pow_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.uniformizer_sub_mem_span (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) (j : D.chart.S →+* WittVector p O) (J : D.deformationRing →+* WittVector p O) (ϖ : O)
    (hJ : J.comp D.deformation.ι₁ = j) (hx : WittVector.teichmuller p ϖ ∣ j (∏ k, D.chart.C.coord k ^ D.chart.C.α k)) :
    J D.deformation.FFn - j (D.chart.C.equation p) ∈
      Ideal.span {WittVector.teichmuller p ϖ * WittVector.teichmuller p ϖ} := by
  have hJι : ∀ z, J (D.deformation.ι₁ z) = j z := fun z => RingHom.congr_fun hJ z
  have h := Ideal.mem_map_of_mem J D.deformation.hFFmod
  rw [Ideal.map_span, map_sub, hJι] at h
  refine (Ideal.span_le.2 ?_) h
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_span_singleton, map_mul, map_mul, hJι, hJι, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.baseMonomialPow_eq, map_pow, map_mul]
  refine dvd_mul_of_dvd_left (mul_dvd_mul hx ?_) _
  exact (hx.trans (dvd_mul_right _ _)).trans (dvd_pow_self _ (by have := Bs.one_le_N; omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.tiltUniformizer_associated_of_tiltRead {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ} {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {τb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p →+* O} {β : Fin D.baseChart.n → O}
    {τb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p →+* O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.IsTiltReading D Vp τb β τb'') :
    ∃ U : O, IsUnit U ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'') = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) * U := by
  classical
  obtain ⟨_, _, _, _, hu⟩ := h
  choose! w hw using hu
  refine ⟨∏ i, (if i ∈ D.chart.C.xs then w i else 1) ^ D.chart.C.α i, ?_, ?_⟩
  · refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => ?_)
    by_cases hi : i ∈ D.chart.C.xs
    · rw [if_pos hi]
      exact (hw i hi).1.pow _
    · rw [if_neg hi, one_pow]
      exact isUnit_one
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ D.chart.C.xs
    · rw [if_pos hi, ← mul_pow]
      show (τb'' (Ideal.Quotient.mk _ (D.chart.C.coord i))) ^ _ = (τb (Ideal.Quotient.mk _ (D.chart.C.coord i)) * w i) ^ _
      rw [(hw i hi).2.1]
    · rw [if_neg hi, D.chart.C.α_zero i hi]
      simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.untiltNorm_le_of_mem_span_pair (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x : WittVector p O) (c : O)
    (h : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ≤ Vp.v c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, h, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.span_pair_congr {R : Type*} [CommRing R] {a a' b b' : R} (ha : Ideal.span {a} = Ideal.span {a'})
    (hb : Ideal.span {b} = Ideal.span {b'}) : Ideal.span ({a, b} : Set R) = Ideal.span {a', b'} := by
  rw [Ideal.span_insert, Ideal.span_insert, ha, hb]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.UniformizerSpans
