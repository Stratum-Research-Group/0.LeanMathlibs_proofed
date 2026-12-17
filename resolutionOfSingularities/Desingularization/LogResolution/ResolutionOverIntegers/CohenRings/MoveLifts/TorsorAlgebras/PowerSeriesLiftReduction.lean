import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.FormalTranslation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace ChartAtlas

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionRestriction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.FormalTranslationOnChart

theorem exists_powerSeries_lift_reduction_of_additive (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] {r M E nB : ℕ} {X : Fin r → K} {T : K}
    (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (p : LocalPresentation k K) (hT0 : Y.TranslationAtZeroEqId) (hADD : Y.TranslationAdditive)
    (hmix : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (⟨M, E, X, Y.θA, Y.ω⟩ : MixedCoordinates K r) T p) (hp : ∀ f ∈ Y.A, HasCoeffsIn (Y.A : Set K) (p.τ f)) :
    ∃ Ψ : Y.Esh →+* MvPowerSeries (Fin p.N) Y.Esh, (∀ e, constantCoeff (Ψ e) = e) ∧
      ∀ (a : Y.A) (e : Y.Esh) (ha : HasCoeffsIn (Y.A : Set K) (p.τ a)), Ideal.Quotient.mk _ a = Y.secondSection e →
        reductionModT Y.A ⟨T, Y.T_mem⟩ (p.τ a) ha = MvPowerSeries.map Y.secondSection (Ψ e) := by
  obtain ⟨hpT, _, eq, hX, hθ, hω⟩ := hmix
  set T' : Y.A := ⟨T, Y.T_mem⟩
  set Q := Y.A ⧸ Ideal.span {T'}
  let φ : Y.A →+* MvPowerSeries (Fin p.N) Q :=
    (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T'}))).comp (expansionRestrictHom Y.A p.τ hp)
  have hTT : p.τ T = C T := by rw [← hpT]; exact p.apply_radius
  have hpT' : expansionRestrictHom Y.A p.τ hp T' = C T' :=
    eq_of_map_val_eq Y.A (by rw [map_val_expansionRestrictHom, map_C]; exact hTT)
  have hφT : φ T' = 0 := by
    change MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T'})) (expansionRestrictHom Y.A p.τ hp T') = 0
    rw [hpT', map_C, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self T'), map_zero]
  let pb : Q →+* MvPowerSeries (Fin p.N) Q :=
    Ideal.Quotient.lift (Ideal.span {T'}) φ (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, hφT, mul_zero])
  have hpb : ∀ x, pb (Ideal.Quotient.mk _ x) = φ x := fun x => Ideal.Quotient.lift_mk _ _ _
  have hpbv : ∀ (a : Y.A) (G : MvPowerSeries (Fin p.N) Y.A),
      p.τ (a : K) = MvPowerSeries.map Y.A.val.toRingHom G →
      pb (Ideal.Quotient.mk _ a) = MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T'})) G := by
    intro a G hG
    rw [hpb]
    change MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T'})) (expansionRestrictHom Y.A p.τ hp a) = _
    have hG' : expansionRestrictHom Y.A p.τ hp a = G := eq_of_map_val_eq Y.A (by rw [map_val_expansionRestrictHom]; exact hG)
    rw [hG']
  have rig : pb.comp Y.s.toRingHom = (C (σ := Fin p.N)).comp Y.s.toRingHom := by
    refine formallyUnramifiedPowerSeriesLiftUnique (IntegralCoordinateRing k r M) Y.Esh Q _ _ ?_ (fun x => ?_)
    · apply MvPolynomial.ringHom_ext
      · rintro ⟨c⟩
        have hc : (MvPolynomial.C (ULift.up c) : IntegralCoordinateRing k r M) = (c : IntegralCoordinateRing k r M) := by
          rw [← map_intCast (MvPolynomial.C : ULift.{u} ℤ →+* IntegralCoordinateRing k r M) c]; rfl
        rw [hc, map_intCast, map_intCast]
      · rintro (l | m)
        · obtain ⟨a, ha, hs⟩ := Y.s_X l
          show pb (Y.s (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X (Sum.inl l)))) =
            C (Y.s (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X (Sum.inl l))))
          rw [hs, hpbv a (C a) (by rw [map_C]; change p.τ (a : K) = C (a : K); rw [ha]; exact hX l), map_C]
        · obtain ⟨a, ha, hs⟩ := Y.s_θ m
          show pb (Y.s (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X (Sum.inr m)))) =
            C (Y.s (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X (Sum.inr m))))
          rw [hs, hpbv a (C a + C T' * MvPowerSeries.X (eq (Sum.inl m))) (by
              rw [map_add, map_mul, map_C, map_C, map_X]
              change p.τ (a : K) = C (a : K) + C T * MvPowerSeries.X (eq (Sum.inl m))
              rw [ha]; exact hθ m),
            map_add, map_mul, map_C, map_C, map_X,
            Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self T'), map_zero, zero_mul, add_zero]
    · change constantCoeff (pb (Y.s x)) = constantCoeff (C (Y.s x))
      generalize Y.s x = y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hpb, constantCoeff_C]
      change constantCoeff (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T'})) (expansionRestrictHom Y.A p.τ hp b)) = _
      rw [constantCoeff_map]
      congr 1
      apply Subtype.ext
      change coeff 0 (p.τ b) = b
      rw [coeff_zero_eq_constantCoeff_apply, p.id0]
  let j : Fin nB → Fin p.N := fun c => eq (Sum.inr (Y.bix c))
  let Φ := awayLiftToMvPowerSeries (Es := Y.Esh) j Y.h Y.h0
  let e₁ : Localization.Away Y.h →+* MvPowerSeries (Fin p.N) Q := (C (σ := Fin p.N)).comp Y.sb
  let e₂ : Localization.Away Y.h →+* MvPowerSeries (Fin p.N) Q := pb.comp Y.sb
  let e₃ : Localization.Away Y.h →+* MvPowerSeries (Fin p.N) Q := (MvPowerSeries.map Y.secondSection).comp Φ
  have h1 : e₂.comp Y.baseMap = e₁.comp Y.baseMap := RingHom.ext fun x => by
    change pb (Y.sb (algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin nB) Y.Esh))) =
      C (Y.sb (algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin nB) Y.Esh)))
    rw [Y.sb_C]; exact RingHom.congr_fun rig x
  have h2 : e₃.comp Y.baseMap = e₁.comp Y.tau := RingHom.ext fun x => by
    change MvPowerSeries.map Y.secondSection (Φ (algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin nB) Y.Esh))) =
      C (Y.sb (Y.tau x))
    rw [awayLiftToMvPowerSeries_algebraMap, evalVarsToMvPowerSeries, MvPolynomial.eval₂Hom_C, map_C]; rfl
  have h3 : ∀ c, e₂ (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)) =
      e₁ (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)) +
      e₃ (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)) := by
    intro c
    obtain ⟨a, ha, hs⟩ := Y.sb_b c
    change pb (Y.sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh))) =
      C (Y.sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh))) +
      MvPowerSeries.map Y.secondSection (Φ (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)))
    rw [awayLiftToMvPowerSeries_algebraMap, evalVarsToMvPowerSeries, MvPolynomial.eval₂Hom_X', map_X, hs,
      hpbv a (C a + MvPowerSeries.X (j c)) (by
        rw [map_add, map_C, map_X]
        change p.τ (a : K) = C (a : K) + MvPowerSeries.X (eq (Sum.inr (Y.bix c)))
        rw [ha]; exact hω (Y.bix c)),
      map_add, map_C, map_X]
  have hadd := hADD (MvPowerSeries (Fin p.N) Q) e₁ e₂ e₃ h1 h2 h3
  let ev : Localization.Away Y.h →+* Y.Esh := (constantCoeff (σ := Fin p.N) (R := Y.Esh)).comp Φ
  have hev1 : ev.comp Y.baseMap = RingHom.id _ := RingHom.ext fun x => by
    change constantCoeff (Φ (algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin nB) Y.Esh))) = x
    rw [awayLiftToMvPowerSeries_algebraMap, constantCoeff_evalVarsToMvPowerSeries, MvPolynomial.constantCoeff_C]
  have hev2 : ∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) Y.Esh)) = 0 := fun b => by
    change constantCoeff (Φ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) Y.Esh))) = 0
    rw [awayLiftToMvPowerSeries_algebraMap, constantCoeff_evalVarsToMvPowerSeries, MvPolynomial.constantCoeff_X]
  have h0 := hT0 ev hev1 hev2
  refine ⟨Φ.comp Y.tau, fun e => RingHom.congr_fun h0 e, fun a e ha hae => ?_⟩
  have hred : reductionModT Y.A T' (p.τ a) ha = pb (Ideal.Quotient.mk _ a) := by
    rw [hpb]; ext d; rfl
  rw [hred, hae]
  exact (RingHom.congr_fun hadd e).symm

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
