import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.ReductionMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift.UnitPolynomialLifts
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {Bl : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : S ⧸ Ideal.span {C.equation p} →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C :=
  Ideal.Quotient.factor (Ideal.span_le.2 (by
    rintro _ rfl
    show C.equation p ∈ Ideal.span {((p : ℕ) : S), ∏ i, C.coord i ^ C.α i}
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient_mk (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient (p := p) C (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := rfl

variable (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p Bl N S₁) (hc0 : constantCoeff G.h₀ = 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_modUniformizer (z : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero G.h₀ hc0 (G.modπ (Ideal.Quotient.mk _ z)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient (p := p) C (G.e z) := by
  set πI := Ideal.span {(algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
        (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))} with hπI
  have hker : ∀ a ∈ πI, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient (p := p) C).comp G.e a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h0 : (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S), ∏ i, C.coord i ^ C.α i}) (∏ k, C.coord k ^ C.α k)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [RingHom.comp_apply, map_mul, map_mul, G.he_s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient_mk, h0, mul_zero]
  let f2 := Ideal.Quotient.lift πI ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient (p := p) C).comp G.e) hker
  let f1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero G.h₀ hc0).comp G.modπ.toRingHom
  have key : f1.comp G.modπ.symm.toRingHom = f2.comp G.modπ.symm.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G.h₀)
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hs := G.hmod_s s
      have hs' : G.modπ.symm (algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) :
          MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))) =
          Ideal.Quotient.mk _ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ s))) := by
        rw [← hs, RingEquiv.symm_apply_apply]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, f1, f2]
      rw [hs', hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, constantCoeff_C]
      show _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient (p := p) C (G.e _)
      rw [G.he_s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient_mk]
    · intro i
      have hb := G.hmod_b i
      have hb' : G.modπ.symm (algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))) =
          Ideal.Quotient.mk _ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.bv i))) := by
        rw [← hb, RingEquiv.symm_apply_apply]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, f1, f2]
      rw [hb', hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, constantCoeff_X]
      show _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient (p := p) C (G.e _)
      rw [G.he_b, map_zero]
  have := congrArg (fun φ => φ (G.modπ (Ideal.Quotient.mk πI z))) key
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply, f1, f2,
    Ideal.Quotient.lift_mk] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_modUniformizer_unit (i : Fin n) (hi : i ∈ C.xs) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero G.h₀ hc0 (G.modπ (Ideal.Quotient.mk _ (G.u i))) = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_modUniformizer, G.he_u i hi, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_modUniformizer_coordinate (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero G.h₀ hc0 (G.modπ (Ideal.Quotient.mk _ (G.tS s))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C (Ideal.Quotient.mk _ s) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_modUniformizer, G.he_t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toBoundaryQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary_mk]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p Bl N S₁) where
  denominator : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)
  constantCoeff_denominator : constantCoeff denominator = 1
  map_denominator : MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C) denominator = G.h₀
  units : Fin n → Localization.Away denominator
  coordinates : Fin n → Localization.Away denominator
  units_spec : ∀ k ∈ C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap G.h₀ denominator map_denominator (units k) = G.modπ (Ideal.Quotient.mk _ (G.u k)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero denominator constantCoeff_denominator (units k) = 1
  coordinates_spec : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap G.h₀ denominator map_denominator (coordinates k) = G.modπ (Ideal.Quotient.mk _ (G.tS (C.coord k))) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero denominator constantCoeff_denominator (coordinates k) = Ideal.Quotient.mk _ (C.coord k)
  coordinates_eq_mul_units : ∀ k ∈ C.xs, coordinates k = algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) _ (MvPolynomial.C (Ideal.Quotient.mk _ (C.coord k))) * units k

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.unitPolynomialLift_nonempty : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift G) := by
  classical
  obtain ⟨h1, hc1, hmap⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_lift_constantCoeff_one C G.h₀ G.h₀0
  have key : ∀ k, ∃ Uk Tk : Localization.Away h1,
      (k ∈ C.xs → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap G.h₀ h1 hmap Uk = G.modπ (Ideal.Quotient.mk _ (G.u k)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h1 hc1 Uk = 1) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap G.h₀ h1 hmap Tk = G.modπ (Ideal.Quotient.mk _ (G.tS (C.coord k))) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h1 hc1 Tk = Ideal.Quotient.mk _ (C.coord k)) ∧
      (k ∈ C.xs → Tk = algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) _ (MvPolynomial.C (Ideal.Quotient.mk _ (C.coord k))) * Uk) := by
    intro k
    by_cases hk : k ∈ C.xs
    · obtain ⟨Uk, hU1, hU2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_lift_evalAtZero G.h₀ h1 hmap hc1 G.h₀0 (G.modπ (Ideal.Quotient.mk _ (G.u k))) 1
        (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_modUniformizer_unit G G.h₀0 k hk, map_one])
      refine ⟨Uk, algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) _ (MvPolynomial.C (Ideal.Quotient.mk _ (C.coord k))) * Uk,
        fun _ => ⟨hU1, hU2⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
      · rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_algebraMap, MvPolynomial.map_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary_mk, hU1, (G.hu k hk).2, map_mul, map_mul, G.hmod_s]
      · rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, constantCoeff_C, hU2, mul_one]
    · obtain ⟨Tk, hT1, hT2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_lift_evalAtZero G.h₀ h1 hmap hc1 G.h₀0 (G.modπ (Ideal.Quotient.mk _ (G.tS (C.coord k))))
        (Ideal.Quotient.mk _ (C.coord k)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_modUniformizer_coordinate G G.h₀0 (C.coord k))
      exact ⟨1, Tk, fun h => absurd h hk, ⟨hT1, hT2⟩, fun h => absurd h hk⟩
  choose U T hU hT hTU using key
  exact ⟨⟨h1, hc1, hmap, U, T, hU, hT, hTU⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift.UnitPolynomialLifts
