import Desingularization.FunctorialResolution.PluckerQuotient.InvariantEvaluation
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation Desingularization.FunctorialResolution.GroupoidSmoothness
open scoped TensorProduct

noncomputable section

namespace OrbitSeparatingFamily

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}
  {e' : Fin r → ℕ} {I : Ideal (FrameGroupoidRing k R r)} {f₀ : R} (d : OrbitSeparatingFamily k R r e' I f₀)

abbrev LocalizedQuotientRing (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) : Type u :=
  Localization.Away (Ideal.Quotient.mk (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) h)

abbrev LocalizedOrbitRing (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) : Type u :=
  Localization.Away (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent (Ideal.Quotient.mk _ h))

lemma localizedMap_algebraMap (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) (c : k) :
    localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h (algebraMap k (d.LocalizedQuotientRing f h) c) = algebraMap k (d.LocalizedOrbitRing f h) c := by
  have h1 := congrArg (fun φ => φ (algebraMap k (QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent) c))
    (localizedMap_comp (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h)
  simp only [RingHom.comp_apply] at h1
  rw [IsScalarTower.algebraMap_apply k (QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent)
    (d.LocalizedQuotientRing f h), h1, quotientAlgebraMap_algebraMap,
    ← IsScalarTower.algebraMap_apply]

private lemma isUnit_of_isUnit_quotient_mk {C : Type u} [CommRing C] {J : Ideal C} (hJ : J ^ 2 = ⊥) {a : C}
    (ha : IsUnit (Ideal.Quotient.mk J a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hn : a * b - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb, map_one, sub_self]
  have hnil : IsNilpotent (a * b - 1) := by
    refine ⟨2, ?_⟩
    have h2 := Ideal.pow_mem_pow hn 2
    rw [hJ, Ideal.mem_bot] at h2
    exact h2
  have hu : IsUnit (a * b - 1 + 1) := hnil.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

private lemma point_eq_of_comp_coordinateMap {f : R} (hff : d.pluckerUnitElement ∣ f) {D : Type u} [CommRing D]
    [Algebra k D] (φ ψ : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D)
    (hb : pointBase φ = pointBase ψ) (hg : pointFrame φ = pointFrame ψ)
    (hc : φ.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) =
      ψ.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent)) : φ = ψ := by
  rw [comp_coordinateMap, comp_coordinateMap, hb, hg] at hc
  have hx : ∀ i, (pointScale φ : D) * GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent
      (pointBase ψ) (pointFrame ψ) i = (pointScale ψ : D) * GroupoidQuotient.invariantEval d.pluckerPolynomial
      d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) i := by
    intro i
    have := congrArg (fun F => F (MvPolynomial.X i)) hc
    simpa only [MvPolynomial.aeval_X] using this
  obtain ⟨b, hb1⟩ := d.invariantEval_unimodular hff (isUnit_pointBase_apply ψ) (pointFrame ψ)
  have hs : (pointScale φ : D) = pointScale ψ := by
    calc (pointScale φ : D) = (pointScale φ : D) * ∑ i, b i * GroupoidQuotient.invariantEval d.pluckerPolynomial
          d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) i := by rw [hb1, mul_one]
      _ = ∑ i, b i * ((pointScale φ : D) * GroupoidQuotient.invariantEval d.pluckerPolynomial
          d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = ∑ i, b i * ((pointScale ψ : D) * GroupoidQuotient.invariantEval d.pluckerPolynomial
          d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) i) := by simp only [hx]
      _ = (pointScale ψ : D) * ∑ i, b i * GroupoidQuotient.invariantEval d.pluckerPolynomial
          d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = pointScale ψ := by rw [hb1, mul_one]
  refine algHom_ext_frameCoordinateRing (fun x => ?_) (fun o => ?_)
  · rw [← pointBase_apply, ← pointBase_apply, hb]
  · cases o with
    | none => rw [← coe_pointScale, ← coe_pointScale, hs]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      rw [← coe_pointFrame, ← coe_pointFrame, hg]

private lemma exists_lift_point (hsE : (sourceAway k R r I f₀).Smooth) {f : R} (hff : d.pluckerUnitElement ∣ f)
    {C : Type u} [CommRing C] [Algebra k C] {J : Ideal C} (hJ : J ^ 2 = ⊥)
    (P0 : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] C)
    (Q0 : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] C ⧸ J)
    (H : ((Ideal.Quotient.mkₐ k J).comp P0).comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) =
      Q0.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent)) :
    ∃ P2 : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] C,
      P2.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) =
        P0.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) ∧
      (Ideal.Quotient.mkₐ k J).comp P2 = Q0 := by
  let P1 : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] C ⧸ J := (Ideal.Quotient.mkₐ k J).comp P0
  have H0 := H
  rw [comp_coordinateMap, comp_coordinateMap] at H
  have hprop : (fun i => (pointScale P1 : C ⧸ J) * GroupoidQuotient.invariantEval d.pluckerPolynomial
      d.pluckerDetExponent (pointBase P1) (pointFrame P1) i) = fun i => (pointScale Q0 : C ⧸ J) *
      GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent (pointBase Q0) (pointFrame Q0) i := by
    funext i
    have := congrArg (fun F => F (MvPolynomial.X i)) H
    simpa only [MvPolynomial.aeval_X] using this
  obtain ⟨x, hxI, hxs, hxt, hxm⟩ := d.exists_arrow_of_coordinateEval_proportional hff (pointBase P1) (pointBase Q0)
    (pointFrame P1) (pointFrame Q0) (pointScale P1) (pointScale Q0) (isUnit_pointBase_apply P1)
    (isUnit_pointBase_apply Q0) hprop
  have hxs' : ∀ a : R, x (sourceMap k R r a) = pointBase P1 a := fun a => RingHom.congr_fun hxs a
  have hxt' : ∀ a : R, x (targetMap k R r a) = pointBase Q0 a := fun a => RingHom.congr_fun hxt a
  have hu₀ : ∀ {D : Type u} [CommRing D] [Algebra k D]
      (ψ : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D), IsUnit (pointBase ψ f₀) := by
    intro D _ _ ψ
    exact isUnit_of_dvd_unit (map_dvd _ d.dvd_baseUnitElement)
      (d.isUnit_baseUnitElement hff (isUnit_pointBase_apply ψ))
  
  let xq : FrameGroupoidRing k R r ⧸ separablePart k R r I →+* C ⧸ J :=
    Ideal.Quotient.lift (separablePart k R r I) x.toRingHom (fun a ha => (RingHom.mem_ker).mp (hxI ha))
  have hxq : IsUnit (xq (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f₀ * targetMap k R r f₀))) := by
    rw [Ideal.Quotient.lift_mk]
    change IsUnit (x (sourceMap k R r f₀ * targetMap k R r f₀))
    rw [map_mul, hxs', hxt']
    exact (hu₀ P1).mul (hu₀ Q0)
  let xS : SeparablePartAway k R r I f₀ →+* C ⧸ J := IsLocalization.Away.lift _ hxq
  have hxS : ∀ a, xS (algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f₀)
      (Ideal.Quotient.mk (separablePart k R r I) a)) = x a := by
    intro a
    rw [show xS (algebraMap _ _ _) = xq (Ideal.Quotient.mk _ a) from
      RingHom.congr_fun (IsLocalization.Away.lift_comp _ hxq) _, Ideal.Quotient.lift_mk]
    rfl
  
  letI : Algebra R (SeparablePartAway k R r I f₀) := (sourceAway k R r I f₀).toAlgebra
  haveI : Algebra.FormallySmooth R (SeparablePartAway k R r I f₀) := hsE.formallySmooth
  letI : Algebra R C := (pointBase P0).toRingHom.toAlgebra
  have hP1 : ∀ a : R, pointBase P1 a = Ideal.Quotient.mk J (pointBase P0 a) := by
    intro a
    rw [pointBase_apply, pointBase_apply]
    rfl
  have hsrc : ∀ a : R, algebraMap R (SeparablePartAway k R r I f₀) a =
      algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f₀)
        (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r a)) := fun _ => rfl
  have hcomm : ∀ a : R, xS (algebraMap R (SeparablePartAway k R r I f₀) a) = algebraMap R (C ⧸ J) a := by
    intro a
    rw [hsrc, hxS, hxs', hP1]
    rfl
  let xSA : SeparablePartAway k R r I f₀ →ₐ[R] C ⧸ J := { xS with commutes' := hcomm }
  have hJn : IsNilpotent J := ⟨2, by rw [hJ, Ideal.zero_eq_bot]⟩
  let xL : SeparablePartAway k R r I f₀ →ₐ[R] C := Algebra.FormallySmooth.lift J hJn xSA
  have hxL : ∀ s, Ideal.Quotient.mk J (xL s) = xS s := fun s => Algebra.FormallySmooth.mk_lift J hJn xSA s
  let xt : FrameGroupoidRing k R r →+* C := xL.toRingHom.comp
    ((algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f₀)).comp
      (Ideal.Quotient.mk (separablePart k R r I)))
  have hxtπ : ∀ a, Ideal.Quotient.mk J (xt a) = x a := by
    intro a
    exact (hxL _).trans (hxS a)
  have hxts : ∀ a : R, xt (sourceMap k R r a) = pointBase P0 a := fun a => xL.commutes a
  let xtA : FrameGroupoidRing k R r →ₐ[k] C :=
    { xt with
      commutes' := fun c => by
        change xt (algebraMap k (FrameGroupoidRing k R r) c) = _
        rw [algebraMap_pairCoordinateRing, hxts]
        exact (pointBase P0).commutes c }
  let σ₂ : R →ₐ[k] C :=
    { xt.comp (targetMap k R r) with
      commutes' := fun c => by
        change xt (targetMap k R r (algebraMap k R c)) = _
        rw [← sourceHom_algebraMap, hxts]
        exact (pointBase P0).commutes c }
  have hσ₂π : ∀ a, Ideal.Quotient.mk J (σ₂ a) = pointBase Q0 a := by
    intro a
    change Ideal.Quotient.mk J (xt (targetMap k R r a)) = _
    rw [hxtπ, hxt']
  have hσ₂f : IsUnit (σ₂ f) := isUnit_of_isUnit_quotient_mk hJ (by rw [hσ₂π]; exact isUnit_pointBase_apply Q0)
  have hdet : IsUnit (pointMatrix xtA.toRingHom).det := by
    have := (isUnit_det_genericMatrix (k := k) (R := R) (r := r)).map xtA.toRingHom
    rw [RingHom.map_det] at this
    exact this
  let Mu : GL (Fin r) C := Matrix.nonsingInvUnit _ hdet
  let g₂ : GL (Fin r) C := Mu * pointFrame P0
  have hxm₂ : pointMatrix xtA.toRingHom = ↑(g₂ * (pointFrame P0)⁻¹) := by
    rw [mul_inv_cancel_right]
    rfl
  have hpt : IsPointOf (separablePart k R r I) xtA.toRingHom := by
    intro a ha
    rw [RingHom.mem_ker]
    change xL (algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f₀)
      (Ideal.Quotient.mk (separablePart k R r I) a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  have hsrc₂ : pointSource xtA.toRingHom = (pointBase P0).toRingHom := RingHom.ext hxts
  obtain ⟨lam, hlam⟩ := d.coordinateEval_proportional_of_arrow hff (pointBase P0) σ₂ (pointFrame P0) g₂ xtA
    (isUnit_pointBase_apply P0) hσ₂f hpt hsrc₂ rfl hxm₂
  let l₂ : Cˣ := pointScale P0 * lam⁻¹
  let P2 : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] C := frameEval f σ₂ g₂ l₂ hσ₂f
  have H2 : P2.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) =
      P0.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) := by
    rw [frameEval_comp_coordinateMap, comp_coordinateMap, hlam]
    congr 1
    funext i
    simp only [l₂, Units.val_mul]
    rw [mul_assoc, Units.inv_mul_cancel_left]
  have hG0 : (↑(pointFrame P0) : Matrix (Fin r) (Fin r) C).map (Ideal.Quotient.mk J) = ↑(pointFrame P1) := by
    ext i j
    rw [Matrix.map_apply, coe_pointFrame, coe_pointFrame]
    rfl
  have hMx : (pointMatrix xtA.toRingHom).map (Ideal.Quotient.mk J) = pointMatrix x.toRingHom := by
    ext i j
    simp only [pointMatrix, Matrix.map_apply]
    exact hxtπ _
  have hPQ : (Ideal.Quotient.mkₐ k J).comp P2 = Q0 := by
    refine d.point_eq_of_comp_coordinateMap hff _ _ ?_ ?_ ?_
    · refine AlgHom.ext fun a => ?_
      rw [pointBase_apply, pointBase_apply, AlgHom.comp_apply, frameEval_algebraMap, MvPolynomial.eval₂_C]
      rw [← pointBase_apply]
      exact hσ₂π a
    · refine Units.ext (Matrix.ext fun i j => ?_)
      rw [coe_pointFrame, coe_pointFrame, AlgHom.comp_apply, frameEval_algebraMap, MvPolynomial.eval₂_X]
      rw [← coe_pointFrame]
      change Ideal.Quotient.mk J ((↑g₂ : Matrix (Fin r) (Fin r) C) i j) = _
      have hg₂ : (↑g₂ : Matrix (Fin r) (Fin r) C).map (Ideal.Quotient.mk J) = ↑(pointFrame Q0) := by
        change ((pointMatrix xtA.toRingHom) * (↑(pointFrame P0) : Matrix (Fin r) (Fin r) C)).map
          (Ideal.Quotient.mk J) = _
        rw [Matrix.map_mul, hMx, hG0, hxm, ← Units.val_mul, inv_mul_cancel_right]
      rw [← hg₂]
      rfl
    · rw [AlgHom.comp_assoc, H2, ← AlgHom.comp_assoc]
      exact H0
  exact ⟨P2, H2, hPQ⟩

private lemma exists_tensor_lift {A B C : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing C]
    [Algebra B C] (J : Ideal C) (φ : B ⊗[A] B →ₐ[B] C ⧸ J) (ψt : B →+* C)
    (hψtA : ∀ a : A, ψt (algebraMap A B a) = algebraMap B C (algebraMap A B a))
    (hψlift : ∀ b : B, Ideal.Quotient.mk J (ψt b) = φ ((1 : B) ⊗ₜ[A] b)) :
    ∃ F : B ⊗[A] B →ₐ[B] C, (Ideal.Quotient.mkₐ B J).comp F = φ := by
  letI : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ψA : B →ₐ[A] C := { ψt with commutes' := hψtA }
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId B C) ψA (fun _ _ => Commute.all _ _), AlgHom.ext fun t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul a b =>
    have e := map_mul φ (a ⊗ₜ[A] (1 : B)) ((1 : B) ⊗ₜ[A] b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at e
    have e3 := φ.commutes a
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at e3
    rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul, e, e3]
    congr 1
    exact hψlift b

set_option maxHeartbeats 800000 in
theorem formallySmooth_localized (hsE : (sourceAway k R r I f₀).Smooth) {f : R} (hff : d.pluckerUnitElement ∣ f)
    (h : MvPolynomial (Fin d.pluckerDim) k) :
    letI := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
    Algebra.FormallySmooth (d.LocalizedOrbitRing f h) (d.LocalizedOrbitRing f h ⊗[d.LocalizedQuotientRing f h] d.LocalizedOrbitRing f h) := by
  letI := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
  refine Algebra.FormallySmooth.of_comp_surjective ?_
  intro C _ _ J hJ φ
  letI : Algebra k C := ((algebraMap (d.LocalizedOrbitRing f h) C).comp
    (algebraMap k (d.LocalizedOrbitRing f h))).toAlgebra
  let ιB : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] d.LocalizedOrbitRing f h :=
    IsScalarTower.toAlgHom k _ _
  let βk : d.LocalizedOrbitRing f h →ₐ[k] C :=
    { algebraMap (d.LocalizedOrbitRing f h) C with commutes' := fun _ => rfl }
  let P0 : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] C := βk.comp ιB
  
  let ψr : d.LocalizedOrbitRing f h →+* C ⧸ J :=
    φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := d.LocalizedQuotientRing f h)
      (A := d.LocalizedOrbitRing f h) (B := d.LocalizedOrbitRing f h)).toRingHom
  have hψr : ∀ b, ψr b = φ (1 ⊗ₜ b) := fun _ => rfl
  have hagree : ∀ a : d.LocalizedQuotientRing f h,
      ψr (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) a) =
        Ideal.Quotient.mk J (algebraMap (d.LocalizedOrbitRing f h) C
          (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) a)) := by
    intro a
    rw [hψr]
    have e1 : (1 : d.LocalizedOrbitRing f h) ⊗ₜ[d.LocalizedQuotientRing f h]
        algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) a =
        algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) a ⊗ₜ[d.LocalizedQuotientRing f h]
          (1 : d.LocalizedOrbitRing f h) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (TensorProduct.smul_tmul a (1 : d.LocalizedOrbitRing f h) (1 : d.LocalizedOrbitRing f h)).symm
    have e3 := φ.commutes (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) a)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at e3
    rw [e1, e3]
    rfl
  have hφl : ∀ a : d.LocalizedOrbitRing f h, φ (a ⊗ₜ[d.LocalizedQuotientRing f h] (1 : d.LocalizedOrbitRing f h)) =
      Ideal.Quotient.mk J (algebraMap (d.LocalizedOrbitRing f h) C a) := by
    intro a
    have e3 := φ.commutes a
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at e3
    rw [e3]
    rfl
  let ψk : d.LocalizedOrbitRing f h →ₐ[k] C ⧸ J :=
    { ψr with
      commutes' := fun c => by
        have e2 : algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h)
            (algebraMap k (d.LocalizedQuotientRing f h) c) = algebraMap k (d.LocalizedOrbitRing f h) c :=
          d.localizedMap_algebraMap f h c
        change ψr (algebraMap k (d.LocalizedOrbitRing f h) c) = _
        rw [← e2]
        exact hagree _ |>.trans (by rw [e2]; rfl) }
  let Q0 : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] C ⧸ J := ψk.comp ιB
  
  have hιB : ∀ q : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent,
      ιB (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent q) =
        algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h)
          (algebraMap _ (d.LocalizedQuotientRing f h) q) := by
    intro q
    have := RingHom.congr_fun
      (localizedMap_comp (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h) q
    exact this.symm
  have hQ : ∀ q : QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent,
      (Ideal.Quotient.mkₐ k J).comp P0 (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent q) =
        Q0 (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent q) := by
    intro q
    change Ideal.Quotient.mk J (βk (ιB _)) = ψr (ιB _)
    rw [hιB, hagree]
    rfl
  have hcm : ∀ p : MvPolynomial (Fin d.pluckerDim) k,
      coordinateMap f d.pluckerPolynomial d.pluckerDetExponent p =
        quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent (Ideal.Quotient.mk _ p) := by
    intro p
    exact RingHom.congr_fun (orbitMap_eq_comp (k := k) f d.pluckerPolynomial d.pluckerDetExponent) p
  have H : ((Ideal.Quotient.mkₐ k J).comp P0).comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) =
      Q0.comp (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply]
    rw [hcm]
    exact hQ _
  obtain ⟨P2, H2, hPQ⟩ := d.exists_lift_point hsE hff hJ P0 Q0 H
  have hP2 : ∀ p, P2 (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent p) =
      P0 (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent p) := fun p => by
    rw [← AlgHom.comp_apply, H2, AlgHom.comp_apply]
  have hunit : IsUnit (P2.toRingHom (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent
      (Ideal.Quotient.mk _ h))) := by
    change IsUnit (P2 (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent (Ideal.Quotient.mk _ h)))
    rw [← hcm, hP2, hcm]
    exact (IsLocalization.Away.algebraMap_isUnit
      (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent (Ideal.Quotient.mk _ h))).map βk
  let ψt : d.LocalizedOrbitRing f h →+* C := IsLocalization.Away.lift _ hunit
  have hψtM : ψt.comp (algebraMap (GroupoidQuotient.MatrixCoordinateLocalization R r f) (d.LocalizedOrbitRing f h)) =
      P2.toRingHom := IsLocalization.Away.lift_comp _ hunit
  have hψtA : ∀ a : d.LocalizedQuotientRing f h,
      ψt (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) a) =
        algebraMap (d.LocalizedOrbitRing f h) C (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) a) := by
    have e : ψt.comp (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h)) =
        (algebraMap (d.LocalizedOrbitRing f h) C).comp (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h)) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers
        (Ideal.Quotient.mk (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) h)) ?_
      refine RingHom.ext fun q => ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [RingHom.comp_apply]
      rw [← hιB]
      change ψt (algebraMap _ _ _) = βk (ιB _)
      rw [← RingHom.comp_apply ψt, hψtM, ← hcm]
      exact hP2 p
    exact fun a => RingHom.congr_fun e a
  have hψlift : (Ideal.Quotient.mk J).comp ψt = ψr := by
    refine IsLocalization.ringHom_ext (Submonoid.powers
      (quotientAlgebraMap f d.pluckerPolynomial d.pluckerDetExponent (Ideal.Quotient.mk _ h))) ?_
    rw [RingHom.comp_assoc, hψtM]
    exact congrArg AlgHom.toRingHom hPQ
  exact exists_tensor_lift J φ ψt hψtA fun b => RingHom.congr_fun hψlift b

end OrbitSeparatingFamily

end

end Desingularization.FunctorialResolution.PluckerQuotient
