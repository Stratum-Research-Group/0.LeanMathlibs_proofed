import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MoveConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.BallPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.CenterValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.SupportAndIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.UnitMonomialLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.FractionsOutsideSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.NaturalResidues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.ResidueMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.SameCentreCongruence
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.BallCentres
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.ball_center (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointKeepsCentre.{u} p := by
  intro sB Bs s X ρ hO _hMC _hE D O _ _ _ Vp hAC _hF1 j₁ τ₁ hL hD τB ρ₀ ιB h hLB hπB hρ hFF hcc ht ε ψ hψ jQ hQ _hOM
    hsp hag
  obtain ⟨hlη, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.ball_point_lift_properties Vp D.baseChart.C (j₁.comp D.baseLift.L.Φ) τB hLB ρ₀ ιB ht ε ψ hψ
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jQ (D.chart.C.equation p)) := hQ.2
  have hηF : Ideal.span {(ψ.toRingHom.comp ιB) (D.baseChart.C.equation p)} = Ideal.span {jQ (D.chart.C.equation p)} := by
    rw [← hsp, ← hFF]; rfl
  obtain ⟨w, hw, hwe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.exists_unit_monomial_lift D.baseChart.C (j₁.comp D.baseLift.L.Φ) hLB
  have hv : Vp.v ρ₀ = Vp.v ((∏ i, τB i ^ D.baseChart.C.α i) ^ Bs.N) := by rw [hρ, map_pow, hπB]
  have hβex := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.exists_teichmuller_correction Vp hAC hξ (π₀ := (∏ i, τB i ^ D.baseChart.C.α i) ^ Bs.N) (w := w ^ Bs.N) (hw.pow _) hv
    (hψ.1 (Fin.castAdd 0 i))
  choose β hβ1 hβ2 using hβex
  obtain ⟨J, hJι, hJb, -, hmv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.lifts_points Vp D.chart.C D.baseChart.C D.baseLift Bs.N D.deformationRing D.deformation hAC Bs.one_le_N j₁ τ₁ β hL hD
    (fun b => (hβ1 b).le)
  have hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (J.comp D.deformation.ψ) (ψ.toRingHom.comp ιB) := by
    have h1 := hmv.1
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.hasSameCenter_ball_point Vp (j₁.comp D.baseLift.L.Φ) ιB (fun x => hcc x) ψ hψ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.hasSameCenter_iff] at h1 h2 ⊢
    intro x
    rw [h2 x, h1 x]
  have hNpow : ∀ jj : D.baseChart.S →+* WittVector p O, jj (∏ l, D.baseChart.C.coord l ^ (Bs.N * D.baseChart.C.α l)) =
      (jj (∏ l, D.baseChart.C.coord l ^ D.baseChart.C.α l)) ^ Bs.N := by
    intro jj
    rw [← map_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← pow_mul, mul_comm]
  have htt : ∀ i, (ψ.toRingHom.comp ιB) (D.baseChart.C.coord i) - (J.comp D.deformation.ψ) (D.baseChart.C.coord i) ∈
      Ideal.span {(ψ.toRingHom.comp ιB) (D.baseChart.C.equation p)} := by
    intro i
    have e1 : (ψ.toRingHom.comp ιB) (D.baseChart.C.coord i) = (j₁.comp D.baseLift.L.Φ) (D.baseChart.C.coord i) +
        (j₁.comp D.baseLift.L.Φ) (D.baseChart.C.logCoordOrOne i) * WittVector.teichmuller p ρ₀ * WittVector.teichmuller p (ε (Fin.castAdd 0 i)) := by
      show ψ (ιB (D.baseChart.C.coord i)) = _
      rw [ht i, map_add, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hψ.2]
      simp only [RingHom.comp_apply]
    have hb := hβ2 i
    rw [map_mul, map_pow] at hb
    rw [hηF, e1, hmv.2 i, hNpow, hwe]
    convert Ideal.mul_mem_left _ (-((j₁.comp D.baseLift.L.Φ) (D.baseChart.C.logCoordOrOne i))) hb using 1
    ring
  have hbase : ∀ x, (ψ.toRingHom.comp ιB) x - (J.comp D.deformation.ψ) x ∈ Ideal.span {jQ (D.chart.C.equation p)} := fun x => by
    rw [← hηF]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.sub_mem_span_of_same_center Vp D.baseChart.C (J.comp D.deformation.ψ) (ψ.toRingHom.comp ιB) hlη hSC htt x
  have hJF : J D.deformation.FFn ∈ Ideal.span {jQ (D.chart.C.equation p)} := by
    obtain ⟨v₀, hv₀, hv₀e⟩ := D.deformation.baseEquation_eq_unit_mul
    have h1 : J (D.deformation.ψ (D.baseChart.C.equation p)) ∈ Ideal.span {jQ (D.chart.C.equation p)} := by
      have h3 : (ψ.toRingHom.comp ιB) (D.baseChart.C.equation p) ∈ Ideal.span {jQ (D.chart.C.equation p)} := by
        rw [← hηF]; exact Ideal.mem_span_singleton_self _
      have h4 := Ideal.sub_mem _ h3 (hbase (D.baseChart.C.equation p))
      rw [sub_sub_cancel] at h4
      exact h4
    rw [hv₀e, map_mul] at h1
    obtain ⟨u, hu⟩ := hv₀.map J
    have e : J D.deformation.FFn = ↑u⁻¹ * (J v₀ * J D.deformation.FFn) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e]; exact Ideal.mul_mem_left _ _ h1
  let r₁ : D.chart.S ⧸ Ideal.span {D.chart.C.equation p} →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp :=
    Ideal.Quotient.lift _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp).comp j₁) (fun a ha => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, map_mul, map_mul, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_zero_iff Vp _).2
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.valuation_constantCoeff_lt_one_of_mem hD (Ideal.mem_span_singleton_self _)), mul_zero])
  obtain ⟨L, hLz, hLres⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.natural_localization_lift Vp D.deformation j₁ β hβ1 J hJι hJb r₁ (fun _ => rfl) hξ hJF
  have hOy : IsDomain (WittVector p O ⧸ Ideal.span {jQ (D.chart.C.equation p)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hξ).2.1
  let α : (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {jQ (D.chart.C.equation p)}) :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp jQ) (fun a ha => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [RingHom.comp_apply, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero])
  let β' : (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {jQ (D.chart.C.equation p)}) :=
    Ideal.Quotient.lift _ (L.comp D.deformation.tS) (fun a ha => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, map_mul, D.deformation.liftHom_equation, mul_zero, map_zero])
  have hα : ∀ x, α (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (jQ x) := fun x => rfl
  have hβ' : ∀ x, β' (Ideal.Quotient.mk _ x) = L (D.deformation.tS x) := fun x => rfl
  obtain ⟨f, hf1, hf2⟩ := D.exists_reduction_comm
  have hagree : ∀ y, α (f y) = β' (f y) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have e : f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (D.baseLift.L.Φ x) := by
      rw [← RingHom.comp_apply, hf1, RingHom.comp_apply]
    rw [e, hα, hβ', D.deformation.htΦ, hLz, Ideal.Quotient.eq]
    have e2 : jQ (D.baseLift.L.Φ x) - J (D.deformation.ψ x) =
        (jQ (D.baseLift.L.Φ x) - ψ (ιB x)) + ((ψ.toRingHom.comp ιB) x - (J.comp D.deformation.ψ) x) := by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    rw [e2]
    exact Ideal.add_mem _ (hag x) (hbase x)
  let P : PrimeSpectrum (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := ⟨RingHom.ker α, RingHom.ker_isPrime α⟩
  have hP : D.chart.c P ∉ (X.π.support : Set X.V) := by
    intro hm
    have hm' : P ∈ (X.π.comap D.chart.c).support := by
      rw [Scheme.IdealSheafData.support_comap]; exact hm
    have hm2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.mem_support_iff_ideal_subset (X.π.comap D.chart.c) P).1 hm'
    rw [D.chart_isStrict.2.2.2.2.1] at hm2
    have hmem : Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) (∏ i, D.chart.C.coord i ^ D.chart.C.α i) ∈ RingHom.ker α :=
      hm2 (Ideal.subset_span (Set.mem_singleton _))
    rw [RingHom.mem_ker, hα, Ideal.Quotient.eq_zero_iff_mem] at hmem
    obtain ⟨τ, hτ⟩ := hQ.1
    obtain ⟨w', hw', he'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.exists_unit_monomial_lift D.chart.C jQ hτ
    rw [he'] at hmem
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.teichmuller_mul_unit_not_mem_span hξ hτ.2.1 hw' hmem
  have key : ∀ c, α c = β' c := by
    intro c
    obtain ⟨a, b, hb, hab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.exists_fraction_outside_support hO D f hf2 P hP c
    have hb' : α (f b) ≠ 0 := fun h0 => hb (RingHom.mem_ker.2 h0)
    have h1 := congrArg α hab
    have h2 := congrArg β' hab
    rw [map_mul] at h1 h2
    have h3 : α c * α (f b) = β' c * α (f b) := by
      rw [h1, hagree a, ← h2, hagree b]
    exact mul_right_cancel₀ hb' h3
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.hasSameCenter_iff]
  intro x
  have h1 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMapQuotient Vp _ hξ) (key (Ideal.Quotient.mk _ x))
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMapQuotient Vp _ hξ (L (D.deformation.tS x)) = r₁ (D.deformation.e (D.deformation.tS x)) := by
    rw [← RingHom.comp_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMapQuotient Vp _ hξ) L, hLres, RingHom.comp_apply]
  rw [D.deformation.he_t] at h2
  exact h1.trans h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.BallCentres
