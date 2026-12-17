import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.WeightInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

universe u w

namespace TorsorGrading

open MvPolynomial

theorem InvolutionOfAdditive.exists_involution_of_additive {A : Type w} [CommRing A] {nB : ℕ} (h : MvPolynomial (Fin nB) A)
    (h0 : constantCoeff h = 1) (tau : A →+* Localization.Away h)
    (hT0 : ∀ ev : Localization.Away h →+* A,
      ev.comp ((algebraMap (MvPolynomial (Fin nB) A) (Localization.Away h)).comp C) = RingHom.id _ →
      (∀ b, ev (algebraMap _ _ (X b : MvPolynomial (Fin nB) A)) = 0) → ev.comp tau = RingHom.id _)
    (hADD : ∀ (D : Type w) [CommRing D] (e₁ e₂ e₃ : Localization.Away h →+* D),
      e₂.comp ((algebraMap (MvPolynomial (Fin nB) A) (Localization.Away h)).comp C) =
        e₁.comp ((algebraMap (MvPolynomial (Fin nB) A) (Localization.Away h)).comp C) →
      e₃.comp ((algebraMap (MvPolynomial (Fin nB) A) (Localization.Away h)).comp C) = e₁.comp tau →
      (∀ b, e₂ (algebraMap _ _ (X b : MvPolynomial (Fin nB) A)) =
        e₁ (algebraMap _ _ (X b : MvPolynomial (Fin nB) A)) + e₃ (algebraMap _ _ (X b : MvPolynomial (Fin nB) A))) →
      e₃.comp tau = e₂.comp tau) (k : ℕ) (nn : MvPolynomial (Fin nB) A)
    (hnk0 : eval₂Hom tau (fun b => -algebraMap _ (Localization.Away h) (X b : MvPolynomial (Fin nB) A)) h *
      algebraMap _ _ h ^ k = algebraMap _ _ nn) :
    constantCoeff nn = 1 ∧
      ∃ (r : Localization.Away h →+* Localization.Away (h * nn)) (ι : Localization.Away (h * nn) →+* Localization.Away (h * nn)),
        r.comp (algebraMap (MvPolynomial (Fin nB) A) (Localization.Away h)) =
          algebraMap (MvPolynomial (Fin nB) A) (Localization.Away (h * nn)) ∧
        (∀ e, ι (algebraMap _ _ (C e : MvPolynomial (Fin nB) A)) = r (tau e)) ∧
        (∀ b, ι (algebraMap _ _ (X b : MvPolynomial (Fin nB) A)) =
          -algebraMap _ _ (X b : MvPolynomial (Fin nB) A)) ∧
        ι.comp ι = RingHom.id _ := by
  classical
  have hu0 : IsUnit (constantCoeff h) := by rw [h0]; exact isUnit_one
  set ev0 : Localization.Away h →+* A := IsLocalization.Away.lift h hu0 with hev0
  have ev0_aM : ∀ q, ev0 (algebraMap _ (Localization.Away h) q) = constantCoeff q :=
    fun q => IsLocalization.Away.lift_eq h hu0 q
  have hev0tau : ev0.comp tau = RingHom.id A :=
    hT0 ev0 (RingHom.ext fun e => by simp [ev0_aM]) (fun b => by simp [ev0_aM])
  set istar : MvPolynomial (Fin nB) A →+* Localization.Away h :=
    eval₂Hom tau (fun b => -algebraMap _ (Localization.Away h) (X b : MvPolynomial (Fin nB) A)) with histar
  have ev0_istar : ev0.comp istar = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro e; simpa [istar] using RingHom.congr_fun hev0tau e
    · intro b; simp [istar, ev0_aM]
  have hnk : istar h * algebraMap _ _ h ^ k = algebraMap _ _ nn := hnk0
  have hn0 : constantCoeff nn = 1 := by
    have := congrArg ev0 hnk
    rw [map_mul, map_pow, ev0_aM, ev0_aM, h0, one_pow, mul_one] at this
    rw [← this, ← RingHom.comp_apply, ev0_istar, h0]
  refine ⟨hn0, ?_⟩
  have hu1 : IsUnit (algebraMap _ (Localization.Away (h * nn)) h) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right h nn)) (IsLocalization.Away.algebraMap_isUnit (h * nn))
  have hun : IsUnit (algebraMap _ (Localization.Away (h * nn)) nn) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left nn h)) (IsLocalization.Away.algebraMap_isUnit (h * nn))
  set r : Localization.Away h →+* (Localization.Away (h * nn)) := IsLocalization.Away.lift h hu1 with hr
  have r_aM : ∀ q, r (algebraMap _ (Localization.Away h) q) = algebraMap _ (Localization.Away (h * nn)) q :=
    fun q => IsLocalization.Away.lift_eq h hu1 q
  set j : MvPolynomial (Fin nB) A →+* (Localization.Away (h * nn)) :=
    eval₂Hom (r.comp tau) (fun b => -algebraMap _ (Localization.Away (h * nn)) (X b : MvPolynomial (Fin nB) A)) with hj
  have hjr : r.comp istar = j := by
    apply MvPolynomial.ringHom_ext
    · intro e; simp [istar, j]
    · intro b; simp [istar, j, r_aM]
  have hjh : IsUnit (j h) := by
    have := congrArg r hnk
    rw [map_mul, map_pow, r_aM, r_aM, ← RingHom.comp_apply, hjr] at this
    exact isUnit_of_mul_isUnit_left (this ▸ hun)
  set J : Localization.Away h →+* (Localization.Away (h * nn)) := IsLocalization.Away.lift h hjh with hJ
  have J_aM : ∀ q, J (algebraMap _ (Localization.Away h) q) = j q :=
    fun q => IsLocalization.Away.lift_eq h hjh q
  have hJtau : J.comp tau = ((algebraMap (MvPolynomial (Fin nB) A) (Localization.Away (h * nn))).comp C).comp (ev0.comp tau) := by
    have := hADD (Localization.Away (h * nn)) r (((algebraMap (MvPolynomial (Fin nB) A) (Localization.Away (h * nn))).comp C).comp ev0) J
      (RingHom.ext fun e => by simp [ev0_aM, r_aM])
      (RingHom.ext fun e => by simp [J_aM, j])
      (fun b => by simp [ev0_aM, r_aM, J_aM, j, add_neg_cancel])
    rw [this]; rfl
  rw [hev0tau, RingHom.comp_id] at hJtau
  have hJistar : J.comp istar = algebraMap (MvPolynomial (Fin nB) A) (Localization.Away (h * nn)) := by
    apply MvPolynomial.ringHom_ext
    · intro e; simpa [istar] using RingHom.congr_fun hJtau e
    · intro b; simp [istar, J_aM, j]
  have hjn : IsUnit (j nn) := by
    have := congrArg J hnk
    rw [map_mul, map_pow, J_aM, J_aM, ← RingHom.comp_apply, hJistar] at this
    rw [← this]; exact hu1.mul (hjh.pow k)
  have hjh1 : IsUnit (j (h * nn)) := by rw [map_mul]; exact hjh.mul hjn
  set ι : (Localization.Away (h * nn)) →+* (Localization.Away (h * nn)) := IsLocalization.Away.lift (h * nn) hjh1 with hι
  have ι_aM : ∀ q, ι (algebraMap _ (Localization.Away (h * nn)) q) = j q := fun q => IsLocalization.Away.lift_eq (h * nn) hjh1 q
  have hιr : ι.comp r = J := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    ext q <;> simp [r_aM, ι_aM, J_aM]
  refine ⟨r, ι, IsLocalization.Away.lift_comp h hu1, fun e => by rw [ι_aM]; simp [j],
    fun b => by rw [ι_aM]; simp [j], ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (h * nn))
  apply MvPolynomial.ringHom_ext
  · intro e
    have := RingHom.congr_fun hιr (tau e)
    simp only [RingHom.comp_apply] at this
    simp only [RingHom.comp_apply] at this ⊢
    rw [ι_aM]
    simp only [j, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, RingHom.id_apply]
    rw [this, ← RingHom.comp_apply J tau, hJtau]; rfl
  · intro b
    rw [RingHom.comp_apply, RingHom.comp_apply, ι_aM]
    simp only [j, coe_eval₂Hom, eval₂_X, map_neg, ι_aM, neg_neg]; rfl

end TorsorGrading

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
