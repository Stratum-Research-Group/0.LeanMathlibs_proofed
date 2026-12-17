import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartProjectionTauDescent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartProjection

theorem tauDescentProperties (p : ℕ) [Fact p.Prime] : DescendedMapInheritsProperties.{u} p := by
  intro n nB S SB _ _ C CB l r r' B τL pr' τE lab hp hD hT hA hF
  obtain rfl := eq_of_isChartProjection p hp (isChartProjection_chartProjection p C r')
  obtain ⟨-, prh', hcomp, htau⟩ := hD
  have hC : ∀ e, prh' (structureMap τL e) = τE.baseMap (projection p C r' e) := fun e => by
    have := RingHom.congr_fun hcomp (MvPolynomial.C e)
    simpa using this
  have hX : ∀ b, prh' (algebraMap _ _ (X b : MvPolynomial (Fin nB) (TorsorCoordRing p C r'))) = τE.fiberCoord b := fun b => by
    have := RingHom.congr_fun hcomp (X b)
    simpa using this
  have hsurj := chartProjection_surjective p C r'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ev hev hb0
    have hu0 : IsUnit (constantCoeff τL.h) := by rw [τL.h0]; exact isUnit_one
    set ev0 : Localization.Away τL.h →+* TorsorCoordRing p C r' := IsLocalization.Away.lift τL.h hu0 with hev0
    have ev0_aM : ∀ q, ev0 (algebraMap _ (Localization.Away τL.h) q) = constantCoeff q :=
      fun q => IsLocalization.Away.lift_eq τL.h hu0 q
    have hT' : ev0.comp τL.tau = RingHom.id _ :=
      hT ev0 (RingHom.ext fun e => by simp [ev0_aM]) (fun b => by simp [ev0_aM])
    have hsq : (projection p C r').comp ev0 = ev.comp prh' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers τL.h)
      apply MvPolynomial.ringHom_ext
      · intro e
        have h1 := hC e
        have h2 := RingHom.congr_fun hev (projection p C r' e)
        simp only [RingHom.comp_apply, RingHom.id_apply] at h1 h2 ⊢
        rw [ev0_aM, constantCoeff_C, h1, h2]
      · intro b
        have h1 := hX b
        simp only [RingHom.comp_apply] at h1 ⊢
        rw [ev0_aM, constantCoeff_X, map_zero, h1, hb0]
    refine RingHom.ext fun y => ?_
    obtain ⟨e, rfl⟩ := hsurj y
    have h3 := RingHom.congr_fun hsq (τL.tau e)
    have h4 := RingHom.congr_fun hT' e
    simp only [RingHom.comp_apply, RingHom.id_apply] at h3 h4 ⊢
    rw [htau, ← h3, h4]
  · intro Dr _ e₁ e₂ e₃ h21 h31 hb
    have key := hA Dr (e₁.comp prh') (e₂.comp prh') (e₃.comp prh')
      (RingHom.ext fun e => by
        show e₂ (prh' (structureMap τL e)) = e₁ (prh' (structureMap τL e))
        rw [hC]; exact RingHom.congr_fun h21 (projection p C r' e))
      (RingHom.ext fun e => by
        show e₃ (prh' (structureMap τL e)) = e₁ (prh' (τL.tau e))
        rw [hC, ← htau]; exact RingHom.congr_fun h31 (projection p C r' e))
      (fun b => by
        show e₂ (prh' _) = e₁ (prh' _) + e₃ (prh' _)
        rw [hX]; exact hb b)
    refine RingHom.ext fun y => ?_
    obtain ⟨e, rfl⟩ := hsurj y
    have := RingHom.congr_fun key e
    simp only [RingHom.comp_apply] at this ⊢
    rw [htau]; exact this
  · intro a
    unfold torsorCoord
    rcases hl : lab a with i | e
    · have hx : projection p C r' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.torsorCoord (p := p) (r' := r') C i.1) = ofChartRing p C C.xs r' (C.coord i) * torsorVar p C C.xs r' (Sum.inl i) := by
        show projection p C r' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ofChartRing (p := p) (r' := r') C (C.coord i) * torsorCoordVar p C r' (Sum.inl i.1)) = _
        rw [map_mul, (isChartProjection_chartProjection p C r').1, (isChartProjection_chartProjection p C r').2.1 i.1 i.2]
      simp only
      rw [← hx, htau, hF.1 i.1 i.2, hC]
    · simp only
      rw [← (isChartProjection_chartProjection p C r').2.2.1 e, htau, hF.2.1 e, hC]
  · intro sB
    rw [← (isChartProjection_chartProjection p C r').1, htau, hF.2.2 sB, hC]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
