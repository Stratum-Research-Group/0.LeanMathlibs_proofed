import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace UniversalReductionRing

open MvPolynomial

universe w

variable {A : Type w} [CommRing A] {nB : ℕ} (h : MvPolynomial (Fin nB) A) (tau : A →+* Localization.Away h)

abbrev extraVarRing := MvPolynomial (Fin nB) (Localization.Away h)

noncomputable abbrev toAway : MvPolynomial (Fin nB) A →+* Localization.Away h := algebraMap _ _

noncomputable def evalShift : MvPolynomial (Fin nB) A →+* extraVarRing h :=
  eval₂Hom ((C : Localization.Away h →+* extraVarRing h).comp ((toAway h).comp C)) (fun b => C (toAway h (X b)) + X b)

noncomputable def evalTau : MvPolynomial (Fin nB) A →+* extraVarRing h :=
  eval₂Hom ((C : Localization.Away h →+* extraVarRing h).comp tau) (fun b => X b)

noncomputable def shiftMulTauEval : extraVarRing h := evalShift h h * evalTau h tau h

abbrev universalRing := Localization.Away (shiftMulTauEval h tau)

noncomputable abbrev toUniversal : extraVarRing h →+* universalRing h tau := algebraMap _ _

theorem isUnit_toUniversal_comp_evalShift_apply : IsUnit (((toUniversal h tau).comp (evalShift h)) h) := by
  have hu : IsUnit (toUniversal h tau (evalShift h h * evalTau h tau h)) :=
    IsLocalization.Away.algebraMap_isUnit (S := universalRing h tau) (shiftMulTauEval h tau)
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem isUnit_toUniversal_comp_evalTau_apply : IsUnit (((toUniversal h tau).comp (evalTau h tau)) h) := by
  have hu : IsUnit (toUniversal h tau (evalShift h h * evalTau h tau h)) :=
    IsLocalization.Away.algebraMap_isUnit (S := universalRing h tau) (shiftMulTauEval h tau)
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

noncomputable def projToUniversal : Localization.Away h →+* universalRing h tau := (toUniversal h tau).comp C

noncomputable def shiftToUniversal : Localization.Away h →+* universalRing h tau := IsLocalization.Away.lift h (isUnit_toUniversal_comp_evalShift_apply h tau)

noncomputable def tauToUniversal : Localization.Away h →+* universalRing h tau := IsLocalization.Away.lift h (isUnit_toUniversal_comp_evalTau_apply h tau)

theorem shiftToUniversal_toAway (q : MvPolynomial (Fin nB) A) : shiftToUniversal h tau (toAway h q) = toUniversal h tau (evalShift h q) :=
  IsLocalization.Away.lift_eq h (isUnit_toUniversal_comp_evalShift_apply h tau) q

theorem tauToUniversal_toAway (q : MvPolynomial (Fin nB) A) : tauToUniversal h tau (toAway h q) = toUniversal h tau (evalTau h tau q) :=
  IsLocalization.Away.lift_eq h (isUnit_toUniversal_comp_evalTau_apply h tau) q

theorem shiftToUniversal_toAway_C (a : A) : shiftToUniversal h tau (toAway h (C a)) = projToUniversal h tau (toAway h (C a)) := by
  rw [shiftToUniversal_toAway]; simp [evalShift, projToUniversal]

theorem shiftToUniversal_toAway_X (b : Fin nB) : shiftToUniversal h tau (toAway h (X b)) = projToUniversal h tau (toAway h (X b)) + toUniversal h tau (X b) := by
  rw [shiftToUniversal_toAway]; simp [evalShift, projToUniversal]

theorem tauToUniversal_toAway_C (a : A) : tauToUniversal h tau (toAway h (C a)) = projToUniversal h tau (tau a) := by
  rw [tauToUniversal_toAway]; simp [evalTau, projToUniversal]

theorem tauToUniversal_toAway_X (b : Fin nB) : tauToUniversal h tau (toAway h (X b)) = toUniversal h tau (X b) := by
  rw [tauToUniversal_toAway]; simp [evalTau]

theorem comp_comap_eq_of_universal (hU : (tauToUniversal h tau).comp tau = (shiftToUniversal h tau).comp tau) (D : Type w) [CommRing D]
    (e₁ e₂ e₃ : Localization.Away h →+* D)
    (h12 : e₂.comp ((toAway h).comp C) = e₁.comp ((toAway h).comp C)) (h13 : e₃.comp ((toAway h).comp C) = e₁.comp tau)
    (hb : ∀ b, e₂ (toAway h (X b)) = e₁ (toAway h (X b)) + e₃ (toAway h (X b))) :
    e₃.comp tau = e₂.comp tau := by
  set u0 : extraVarRing h →+* D := eval₂Hom e₁ (fun b => e₃ (toAway h (X b))) with hu0
  have hu2 : u0.comp (evalShift h) = e₂.comp (toAway h) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have ha := RingHom.congr_fun h12 a
      simp only [RingHom.comp_apply] at ha
      simp [u0, evalShift, ha]
    · intro b
      simp [u0, evalShift, hb]
  have hu3 : u0.comp (evalTau h tau) = e₃.comp (toAway h) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have ha := RingHom.congr_fun h13 a
      simp only [RingHom.comp_apply] at ha
      simp [u0, evalTau, ha]
    · intro b
      simp [u0, evalTau]
  have hunit : IsUnit (u0 (shiftMulTauEval h tau)) := by
    have ha := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h
    rw [shiftMulTauEval, map_mul, ← RingHom.comp_apply u0, hu2, ← RingHom.comp_apply u0, hu3]
    exact (ha.map e₂).mul (ha.map e₃)
  set u : universalRing h tau →+* D := IsLocalization.Away.lift (shiftMulTauEval h tau) hunit with hu
  have u_iU : ∀ q, u (toUniversal h tau q) = u0 q := fun q => IsLocalization.Away.lift_eq (shiftMulTauEval h tau) hunit q
  have hue2 : u.comp (shiftToUniversal h tau) = e₂ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    refine RingHom.ext fun q => ?_
    show u (shiftToUniversal h tau (toAway h q)) = e₂ (toAway h q)
    rw [shiftToUniversal_toAway, u_iU, ← RingHom.comp_apply u0, hu2, RingHom.comp_apply]
  have hue3 : u.comp (tauToUniversal h tau) = e₃ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    refine RingHom.ext fun q => ?_
    show u (tauToUniversal h tau (toAway h q)) = e₃ (toAway h q)
    rw [tauToUniversal_toAway, u_iU, ← RingHom.comp_apply u0, hu3, RingHom.comp_apply]
  rw [← hue2, ← hue3, RingHom.comp_assoc, hU, ← RingHom.comp_assoc]

end UniversalReductionRing

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
