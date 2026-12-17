import Desingularization.FunctorialResolution.JetTubes.FrameLocalization.FramePolynomialEvaluation
universe u

namespace Desingularization.FunctorialResolution.JetTubes.FrameLocalization

open Desingularization.FunctorialResolution.GroupoidQuotient MvPolynomial

noncomputable section

section

variable {R : Type u} [CommRing R] {r : ℕ} (fS : R) {F : Type u} [Field F] (ι : R →+* F) (D : Fin r → F)

def framePolyEvalDiagonal : MvPolynomial (Option (Fin r × Fin r)) R →+* F :=
  eval₂Hom ι (fun o => Option.elim o 1 (fun ab => Matrix.diagonal D ab.1 ab.2))

lemma framePolyEvalDiagonal_den_isUnit (hD : ∀ a, D a ≠ 0) (hf : ι fS ≠ 0) : IsUnit (framePolyEvalDiagonal ι D (frameDenominator (r := r) fS)) := by
  rw [isUnit_iff_ne_zero]
  have hdet : framePolyEvalDiagonal ι D
      (Matrix.of fun a b : Fin r => (X (some (a, b)) : MvPolynomial (Option (Fin r × Fin r)) R)).det =
      (Matrix.diagonal D).det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [framePolyEvalDiagonal, RingHom.mapMatrix_apply]
  simp only [frameDenominator, map_mul, hdet, Matrix.det_diagonal]
  have h1 : framePolyEvalDiagonal ι D (X none : MvPolynomial (Option (Fin r × Fin r)) R) = 1 := by
    simp [framePolyEvalDiagonal]
  have h2 : framePolyEvalDiagonal ι D (C fS : MvPolynomial (Option (Fin r × Fin r)) R) = ι fS := by
    simp [framePolyEvalDiagonal]
  rw [h1, h2, one_mul]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hD a) hf

def frameLiftField (hD : ∀ a, D a ≠ 0) (hf : ι fS ≠ 0) : MatrixCoordinateLocalization R r fS →+* F :=
  IsLocalization.Away.lift (frameDenominator (r := r) fS) (framePolyEvalDiagonal_den_isUnit fS ι D hD hf)

end

section

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r L : ℕ} (M : ℕ) (fS : R)
  (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r fS) {B : Type u} [CommRing B] [Algebra k B]
  (σ : R →+* B) (G : Matrix (Fin r) (Fin r) B) (l : B) {fB : B} (hf : σ fS = fB) (h : IsUnit (G.det * l))
  (T : B) (a : Fin L → B) (Xr : Fin r → B)

theorem coordinateEval_injective_of_diagonal_specialization {F : Type u} [Field F] (χ3 : B →+* F) (ι : R →+* F) (hσ : ∀ c, χ3 (σ c) = ι c)
    (D : Fin r → F) (hD : ∀ a, D a ≠ 0) (hfι : ι fS ≠ 0) (hG : ∀ a b, χ3 (G a b) = Matrix.diagonal D a b)
    (hl : χ3 l = 1) (t : F) (hT : χ3 T = t) (A : Fin L → F) (ha : ∀ l', χ3 (a l') = A l') (Xg : Fin r → F)
    (hXr : ∀ a', χ3 (Xr a') = Xg a') (Φ : MvPolynomial (Fin L ⊕ Unit ⊕ Fin r) k →+* F)
    (hΦk : ∀ x : k, Φ (C x) = χ3 (algebraMap k B x))
    (hΦc : ∀ l', Φ (X (Sum.inl l')) = frameLiftField fS ι D hD hfι (c1 (X l')) + t ^ M * A l')
    (hΦT : Φ (X (Sum.inr (Sum.inl ()))) = t)
    (hΦx : ∀ b, Φ (X (Sum.inr (Sum.inr b))) = Xg b * D b) (hΦ : Function.Injective Φ) :
    Function.Injective (coordinateEval M fS c1 σ G l hf h T a Xr) := by
  have hu : IsUnit (χ3 fB) := by
    rw [← hf, hσ]
    exact isUnit_iff_ne_zero.2 hfι
  let Lm : Localization.Away fB →+* F := IsLocalization.Away.lift fB hu
  have hL : ∀ b, Lm (algebraMap B _ b) = χ3 b := fun b => IsLocalization.lift_eq _ _
  have hη : ∀ p, frameLiftField fS ι D hD hfι
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) p) =
      framePolyEvalDiagonal ι D p := fun p => IsLocalization.lift_eq _ _
  have hC : ∀ c, frameLiftField fS ι D hD hfι
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (C c)) =
      χ3 (σ c) := by
    intro c
    rw [hη, hσ]
    simp [framePolyEvalDiagonal]
  have hN : frameLiftField fS ι D hD hfι
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X none)) =
      χ3 l := by
    rw [hη, hl]
    simp [framePolyEvalDiagonal]
  have hS : ∀ a b, frameLiftField fS ι D hD hfι
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X (some (a, b)))) =
      χ3 (G a b) := by
    intro a b
    rw [hη, hG]
    simp [framePolyEvalDiagonal]
  have hΦeq : ∀ p, Φ p = Lm (coordinateEval M fS c1 σ G l hf h T a Xr p) := by
    intro p
    apply mvPolynomial_eval_eq_comp_of_C_X
    · intro x
      rw [hΦk, ← hL]
      simp [coordinateEval]
    · intro v
      rw [coordinateEval_X, coordinateValues_map_of_frame_ring M fS c1 σ G l hf h T a Xr χ3 Lm hL
        (frameLiftField fS ι D hD hfι) hC hN hS v]
      rcases v with l' | u | b
      · simp [hΦc, hT, ha]
      · simp [hΦT, hT]
      · simp [hΦx, hXr, hG, Matrix.diagonal_apply]
  intro p q hpq
  apply hΦ
  rw [hΦeq p, hΦeq q, hpq]

lemma add_pow_mul_sub_div {F : Type u} [Field F] (c y t : F) (M : ℕ) (ht : t ≠ 0) : c + t ^ M * ((y - c) / t ^ M) = y := by
  rw [mul_div_cancel₀ (y - c) (pow_ne_zero M ht)]
  ring

lemma mul_div_cancel_of_ne_zero {F : Type u} [Field F] (a b : F) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_div_cancel₀ a hb]

lemma subsingleton_of_isLocalization {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R' S'] (M : Submonoid R')
    [IsLocalization M S'] [Subsingleton R'] : Subsingleton S' := by
  have h10 : (1 : S') = 0 := by
    rw [← map_one (algebraMap R' S'), Subsingleton.elim (1 : R') 0, map_zero]
  exact subsingleton_of_zero_eq_one h10.symm

lemma mvPolynomial_subsingleton {σ' R' : Type*} [CommSemiring R'] [Subsingleton R'] : Subsingleton (MvPolynomial σ' R') := by
  have h10 : (1 : MvPolynomial σ' R') = 0 := by
    rw [← C_1, Subsingleton.elim (1 : R') 0, C_0]
  exact subsingleton_of_zero_eq_one h10.symm

end

theorem eval_injective_of_parameter_injective {k E : Type u} [Field k] [CommRing E] [Algebra k E] {L r : ℕ} (t0 : E)
    (ht : Function.Injective (eval₂Hom (algebraMap k E) (fun _ : Unit => t0))) :
    Function.Injective (eval₂Hom (C.comp (algebraMap k E)) (Sum.elim (fun l => X (Sum.inl l))
      (Sum.elim (fun _ => C t0) (fun b => X (Sum.inr b)))) :
        MvPolynomial (Fin L ⊕ Unit ⊕ Fin r) k →+* MvPolynomial (Fin L ⊕ Fin r) E) := by
  let e : Fin L ⊕ Unit ⊕ Fin r ≃ (Fin L ⊕ Fin r) ⊕ Unit :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm
  have H : Function.Injective ((map (eval₂Hom (algebraMap k E) (fun _ : Unit => t0))).comp
      ((sumRingEquiv k (Fin L ⊕ Fin r) Unit).toRingHom.comp (rename e).toRingHom)) :=
    (map_injective _ ht).comp ((sumRingEquiv k (Fin L ⊕ Fin r) Unit).injective.comp (rename_injective e e.injective))
  convert H using 2
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [sumRingEquiv_C]
  · rintro (i | u | b) <;> simp [e, sumRingEquiv_X_inl, sumRingEquiv_X_inr]

end

end Desingularization.FunctorialResolution.JetTubes.FrameLocalization
