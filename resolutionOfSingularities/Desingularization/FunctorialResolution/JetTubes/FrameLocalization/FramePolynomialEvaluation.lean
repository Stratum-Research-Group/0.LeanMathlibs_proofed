import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
universe u

namespace Desingularization.FunctorialResolution.JetTubes.FrameLocalization

open Desingularization.FunctorialResolution.GroupoidQuotient MvPolynomial

noncomputable section

section

variable {R : Type u} [CommRing R] {r : ℕ} (fS : R) {B : Type u} [CommRing B]
  (σ : R →+* B) (G : Matrix (Fin r) (Fin r) B) (l : B) {fB : B}

abbrev frameDenominator : MvPolynomial (Option (Fin r × Fin r)) R :=
  (X none : MvPolynomial (Option (Fin r × Fin r)) R) *
    (Matrix.of fun a b : Fin r => (X (some (a, b)) : MvPolynomial (Option (Fin r × Fin r)) R)).det * C fS

def framePolyEval (fB : B) : MvPolynomial (Option (Fin r × Fin r)) R →+* Localization.Away fB :=
  eval₂Hom ((algebraMap B (Localization.Away fB)).comp σ)
    (fun o => algebraMap B (Localization.Away fB) (Option.elim o l (fun ab => G ab.1 ab.2)))

lemma framePolyEval_C (c : R) : framePolyEval σ G l fB (C c) = algebraMap B (Localization.Away fB) (σ c) := by
  simp only [framePolyEval, eval₂Hom_C, RingHom.comp_apply]

lemma framePolyEval_X_none : framePolyEval σ G l fB (X none) = algebraMap B (Localization.Away fB) l := by
  simp only [framePolyEval, eval₂Hom_X', Option.elim_none]

lemma framePolyEval_X_some (a b : Fin r) : framePolyEval σ G l fB (X (some (a, b))) = algebraMap B (Localization.Away fB) (G a b) := by
  simp only [framePolyEval, eval₂Hom_X', Option.elim_some]

variable {σ G l fS}

lemma framePolyEval_den_isUnit (hf : σ fS = fB) (h : IsUnit (G.det * l)) : IsUnit (framePolyEval σ G l fB (frameDenominator (r := r) fS)) := by
  have hdet : framePolyEval σ G l fB
      (Matrix.of fun a b : Fin r => (X (some (a, b)) : MvPolynomial (Option (Fin r × Fin r)) R)).det =
      algebraMap B (Localization.Away fB) G.det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, framePolyEval_X_some]
  simp only [frameDenominator, map_mul, framePolyEval_X_none, hdet, framePolyEval_C, hf]
  refine IsUnit.mul ?_ (IsLocalization.Away.algebraMap_isUnit fB)
  have hu := h.map (algebraMap B (Localization.Away fB))
  rwa [map_mul, mul_comm] at hu

variable (fS σ G l)

def frameLiftAway (hf : σ fS = fB) (h : IsUnit (G.det * l)) : MatrixCoordinateLocalization R r fS →+* Localization.Away fB :=
  IsLocalization.Away.lift (frameDenominator (r := r) fS) (framePolyEval_den_isUnit hf h)

lemma frameLiftAway_ext {Λ : Type u} [CommRing Λ] (hf : σ fS = fB) (h : IsUnit (G.det * l)) (ξ : B →+* Λ)
    (L : Localization.Away fB →+* Λ) (hL : ∀ b, L (algebraMap B _ b) = ξ b) (η : MatrixCoordinateLocalization R r fS →+* Λ)
    (hC : ∀ c, η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (C c)) = ξ (σ c)) (hN : η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X none)) = ξ l)
    (hS : ∀ a b, η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X (some (a, b)))) = ξ (G a b)) (z : MatrixCoordinateLocalization R r fS) :
    L (frameLiftAway fS σ G l hf h z) = η z := by
  have key : L.comp (frameLiftAway fS σ G l hf h) = η := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (frameDenominator (r := r) fS))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, frameLiftAway, IsLocalization.Away.lift_eq, framePolyEval_C, hL, hC]
    · intro o
      rcases o with _ | ⟨a, b⟩
      · simp only [RingHom.comp_apply, frameLiftAway, IsLocalization.Away.lift_eq, framePolyEval_X_none, hL, hN]
      · simp only [RingHom.comp_apply, frameLiftAway, IsLocalization.Away.lift_eq, framePolyEval_X_some, hL, hS]
  exact RingHom.congr_fun key z

end

section

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r L : ℕ} (M : ℕ) (fS : R)
  (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r fS) {B : Type u} [CommRing B] [Algebra k B]
  (σ : R →+* B) (G : Matrix (Fin r) (Fin r) B) (l : B) {fB : B} (hf : σ fS = fB) (h : IsUnit (G.det * l))
  (T : B) (a : Fin L → B) (Xr : Fin r → B)

def coordinateValues : Fin L ⊕ Unit ⊕ Fin r → Localization.Away fB :=
  Sum.elim (fun l' => frameLiftAway fS σ G l hf h (c1 (X l')) + algebraMap B _ (T ^ M * a l'))
    (Sum.elim (fun _ => algebraMap B _ T) (fun b => algebraMap B _ (∑ a', Xr a' * G a' b)))

def coordinateEval : MvPolynomial (Fin L ⊕ Unit ⊕ Fin r) k →+* Localization.Away fB :=
  eval₂Hom ((algebraMap B (Localization.Away fB)).comp (algebraMap k B)) (coordinateValues M fS c1 σ G l hf h T a Xr)

lemma coordinateEval_X (v) : coordinateEval M fS c1 σ G l hf h T a Xr (X v) = coordinateValues M fS c1 σ G l hf h T a Xr v := by
  simp only [coordinateEval, eval₂Hom_X']

lemma coordinateValues_map {Λ : Type u} [CommRing Λ] (ξ : B →+* Λ) (Lm : Localization.Away fB →+* Λ)
    (hL : ∀ b, Lm (algebraMap B _ b) = ξ b) (η : MatrixCoordinateLocalization R r fS →+* Λ)
    (hC : ∀ c, η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (C c)) = ξ (σ c)) (hN : η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X none)) = ξ l)
    (hS : ∀ a b, η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X (some (a, b)))) = ξ (G a b)) (v : Fin L ⊕ Unit ⊕ Fin r) :
    Lm (coordinateValues M fS c1 σ G l hf h T a Xr v) = Sum.elim (fun l' => η (c1 (X l')) + ξ (T ^ M * a l'))
      (Sum.elim (fun _ => ξ T) (fun b => ξ (∑ a', Xr a' * G a' b))) v := by
  rcases v with l' | u | b
  · simp only [coordinateValues, Sum.elim_inl, map_add, hL]
    rw [frameLiftAway_ext fS σ G l hf h ξ Lm hL η hC hN hS]
  · simp only [coordinateValues, Sum.elim_inr, Sum.elim_inl, hL]
  · simp only [coordinateValues, Sum.elim_inr, hL]

lemma coordinateEval_map {F : Type u} [CommRing F] [Algebra k F] (ξ : B →+* F) (hk : ∀ x : k, ξ (algebraMap k B x) = algebraMap k F x)
    (Lm : Localization.Away fB →+* F) (hL : ∀ b, Lm (algebraMap B _ b) = ξ b) (ψ : MvPolynomial (Fin L ⊕ Unit ⊕ Fin r) k →ₐ[k] F)
    (hψ : ∀ v, ψ (X v) = Lm (coordinateValues M fS c1 σ G l hf h T a Xr v)) :
    (ψ : MvPolynomial (Fin L ⊕ Unit ⊕ Fin r) k →+* F) = Lm.comp (coordinateEval M fS c1 σ G l hf h T a Xr) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.coe_coe, RingHom.comp_apply, MvPolynomial.algHom_C, coordinateEval, eval₂Hom_C, hL, hk]
  · intro v
    simp only [RingHom.coe_coe, RingHom.comp_apply, hψ, coordinateEval_X]

lemma coordinateEval_map_apply {F : Type u} [CommRing F] [Algebra k F] (ξ : B →+* F)
    (hk : ∀ x : k, ξ (algebraMap k B x) = algebraMap k F x)
    (Lm : Localization.Away fB →+* F) (hL : ∀ b, Lm (algebraMap B _ b) = ξ b)
    (ψ : MvPolynomial (Fin L ⊕ Unit ⊕ Fin r) k →ₐ[k] F)
    (hψ : ∀ v, ψ (X v) = Lm (coordinateValues M fS c1 σ G l hf h T a Xr v)) (x : MvPolynomial (Fin L ⊕ Unit ⊕ Fin r) k) :
    ψ x = Lm (coordinateEval M fS c1 σ G l hf h T a Xr x) := by
  have e := coordinateEval_map M fS c1 σ G l hf h T a Xr ξ hk Lm hL ψ hψ
  exact RingHom.congr_fun e x

lemma coordinateValues_map_of_frame_ring {Λ : Type u} [CommRing Λ] (ξ : B →+* Λ) (Lm : Localization.Away fB →+* Λ)
    (hL : ∀ b, Lm (algebraMap B _ b) = ξ b) (η : MatrixCoordinateLocalization R r fS →+* Λ)
    (hC : ∀ c, η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (C c)) = ξ (σ c))
    (hN : η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X none)) = ξ l)
    (hS : ∀ a b, η (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r fS) (X (some (a, b)))) = ξ (G a b))
    (v : Fin L ⊕ Unit ⊕ Fin r) :
    Lm (coordinateValues M fS c1 σ G l hf h T a Xr v) = Sum.elim (fun l' => η (c1 (X l')) + ξ T ^ M * ξ (a l'))
      (Sum.elim (fun _ => ξ T) (fun b => ∑ a', ξ (Xr a') * ξ (G a' b))) v := by
  rw [coordinateValues_map M fS c1 σ G l hf h T a Xr ξ Lm hL η hC hN hS v]
  rcases v with l' | u | b
  · simp only [Sum.elim_inl, map_mul, map_pow]
  · simp only [Sum.elim_inr, Sum.elim_inl]
  · simp only [Sum.elim_inr, map_sum, map_mul]

end

lemma mvPolynomial_eval_eq_comp_of_C_X {σ' : Type*} {R A F : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring F]
    (φ : MvPolynomial σ' R →+* F) (ψ : MvPolynomial σ' R →+* A) (Lm : A →+* F)
    (hC : ∀ x, φ (C x) = Lm (ψ (C x))) (hX : ∀ i, φ (X i) = Lm (ψ (X i))) (p : MvPolynomial σ' R) :
    φ p = Lm (ψ p) := by
  have e : φ = Lm.comp ψ := MvPolynomial.ringHom_ext (fun x => hC x) (fun i => hX i)
  exact RingHom.congr_fun e p

theorem away_lift_eq_of_fraction_eq {B F Λ : Type u} [CommRing B] [CommRing F] [Algebra B F] [CommRing Λ] {s t : B}
    (fs : Localization.Away s →+* F) (ft : Localization.Away t →+* F)
    (hfs : ∀ b, fs (algebraMap B _ b) = algebraMap B F b) (hft : ∀ b, ft (algebraMap B _ b) = algebraMap B F b)
    (hinj : Function.Injective (algebraMap B F)) (y : Localization.Away s) (z : Localization.Away t)
    (h : fs y = ft z) (ξ : B →+* Λ) (us : IsUnit (ξ s)) (ut : IsUnit (ξ t)) :
    IsLocalization.Away.lift s us y = IsLocalization.Away.lift t ut z := by
  obtain ⟨⟨b, p⟩, hy⟩ := IsLocalization.surj (Submonoid.powers s) y
  obtain ⟨⟨c, q⟩, hz⟩ := IsLocalization.surj (Submonoid.powers t) z
  simp only at hy hz
  obtain ⟨n, hn⟩ := p.2
  obtain ⟨m, hm⟩ := q.2
  have hpU : IsUnit (ξ (p : B)) := by rw [← hn, map_pow]; exact us.pow n
  have hqU : IsUnit (ξ (q : B)) := by rw [← hm, map_pow]; exact ut.pow m
  have h1 : fs y * algebraMap B F (p : B) = algebraMap B F b := by
    rw [← hfs, ← hfs, ← map_mul, hy]
  have h2 : ft z * algebraMap B F (q : B) = algebraMap B F c := by
    rw [← hft, ← hft, ← map_mul, hz]
  have hF : algebraMap B F (b * q) = algebraMap B F (c * p) := by
    rw [map_mul, map_mul, ← h1, ← h2, h]
    ring
  have hB := hinj hF
  have ly : IsLocalization.Away.lift s us y * ξ p = ξ b := by
    rw [← IsLocalization.Away.lift_eq (S := Localization.Away s) s us (p : B), ← map_mul, hy, IsLocalization.Away.lift_eq]
  have lz : IsLocalization.Away.lift t ut z * ξ q = ξ c := by
    rw [← IsLocalization.Away.lift_eq (S := Localization.Away t) t ut (q : B), ← map_mul, hz, IsLocalization.Away.lift_eq]
  refine (hpU.mul hqU).mul_left_injective ?_
  dsimp only
  calc IsLocalization.Away.lift s us y * (ξ p * ξ q)
      = (IsLocalization.Away.lift s us y * ξ p) * ξ q := by ring
    _ = ξ (b * q) := by rw [ly, map_mul]
    _ = ξ (c * p) := by rw [hB]
    _ = (IsLocalization.Away.lift t ut z * ξ q) * ξ p := by rw [lz, map_mul]
    _ = IsLocalization.Away.lift t ut z * (ξ p * ξ q) := by ring

end

end Desingularization.FunctorialResolution.JetTubes.FrameLocalization
