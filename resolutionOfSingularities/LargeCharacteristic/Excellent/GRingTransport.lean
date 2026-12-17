import LargeCharacteristic.StatementExcellent

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

def GRingTransportCondition (O : Type u) [CommRing O] [IsLocalRing O] : Prop :=
  ∀ (P : Ideal O) [P.IsPrime] (L : Type u) [Field L] [Algebra O L] [Algebra P.ResidueField L]
    [IsScalarTower O P.ResidueField L] [FiniteDimensional P.ResidueField L],
    IsRegularRing (TensorProduct O (AdicCompletion (IsLocalRing.maximalIdeal O) O) L)

theorem isGRing_iff_gRingTransportCondition (R : Type u) [CommRing R] :
    IsGRing R ↔ ∀ (x : Ideal R) [x.IsPrime], GRingTransportCondition (Localization.AtPrime x) :=
  Iff.rfl

open IsLocalRing

section Completion

variable {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] (e : O ≃+* O')

private theorem gRingTransport_le_comap (n : ℕ) :
    maximalIdeal O ^ n ≤ (maximalIdeal O' ^ n).comap (e : O →+* O') := by
  have h : maximalIdeal O ≤ (maximalIdeal O').comap (e : O →+* O') := by
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    intro hu
    apply hx
    have := hu.map (e.symm : O' →+* O)
    simpa using this
  exact (Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow _ n)

private def gRingTransport_quot (n : ℕ) :
    O ⧸ maximalIdeal O ^ n →+* O' ⧸ maximalIdeal O' ^ n :=
  Ideal.quotientMap _ (e : O →+* O') (gRingTransport_le_comap e n)

private theorem gRingTransport_quot_mk (n : ℕ) (a : O) :
    gRingTransport_quot e n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) :=
  Ideal.quotientMap_mk

private theorem gRingTransport_factorPow_evalₐ {R : Type u} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h := SModEq.sub_mem.1 (s.2 hle)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  simpa using neg_mem h

private theorem gRingTransport_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal O') hle).comp
        ((gRingTransport_quot e n).comp (AdicCompletion.evalₐ (maximalIdeal O) n).toRingHom) =
      (gRingTransport_quot e m).comp (AdicCompletion.evalₐ (maximalIdeal O) m).toRingHom := by
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← gRingTransport_factorPow_evalₐ _ hle x]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal O) n x)
      rw [← ha, gRingTransport_quot_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
        Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, gRingTransport_quot_mk]

private def gRingTransport_hom :
    AdicCompletion (maximalIdeal O) O →+* AdicCompletion (maximalIdeal O') O' :=
  AdicCompletion.liftRingHom (maximalIdeal O')
    (fun n => (gRingTransport_quot e n).comp (AdicCompletion.evalₐ (maximalIdeal O) n).toRingHom)
    (gRingTransport_compat e)

private theorem gRingTransport_evalₐ_hom (n : ℕ) (x : AdicCompletion (maximalIdeal O) O) :
    AdicCompletion.evalₐ (maximalIdeal O') n (gRingTransport_hom e x) =
      gRingTransport_quot e n (AdicCompletion.evalₐ (maximalIdeal O) n x) :=
  AdicCompletion.evalₐ_liftRingHom _ _ (gRingTransport_compat e) n x

private theorem gRingTransport_hom_symm (x : AdicCompletion (maximalIdeal O) O) :
    gRingTransport_hom e.symm (gRingTransport_hom e x) = x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [gRingTransport_evalₐ_hom, gRingTransport_evalₐ_hom]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal O) n x)
  rw [← ha, gRingTransport_quot_mk, gRingTransport_quot_mk, RingEquiv.symm_apply_apply]

private def gRingTransport_equiv :
    AdicCompletion (maximalIdeal O) O ≃+* AdicCompletion (maximalIdeal O') O' where
  toFun := gRingTransport_hom e
  invFun := gRingTransport_hom e.symm
  left_inv := gRingTransport_hom_symm e
  right_inv y := by simpa using gRingTransport_hom_symm e.symm y
  map_mul' := map_mul _
  map_add' := map_add _

private theorem gRingTransport_equiv_algebraMap (a : O) :
    gRingTransport_equiv e (algebraMap O (AdicCompletion (maximalIdeal O) O) a) =
      algebraMap O' (AdicCompletion (maximalIdeal O') O') (e a) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  change AdicCompletion.evalₐ _ n (gRingTransport_hom e _) = _
  rw [gRingTransport_evalₐ_hom, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.evalₐ_of, gRingTransport_quot_mk,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalₐ_of]

end Completion

section Tensor

variable {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] (e : O ≃+* O')
  (L : Type u) [CommRing L] [Algebra O' L]

open TensorProduct in

private def gRingTransport_tensorEquiv :
    letI : Algebra O L := ((algebraMap O' L).comp (e : O →+* O')).toAlgebra
    AdicCompletion (maximalIdeal O) O ⊗[O] L ≃+* AdicCompletion (maximalIdeal O') O' ⊗[O'] L := by
  letI : Algebra O L := ((algebraMap O' L).comp (e : O →+* O')).toAlgebra
  letI : Algebra O (AdicCompletion (maximalIdeal O') O' ⊗[O'] L) := ((algebraMap O' (AdicCompletion (maximalIdeal O') O' ⊗[O'] L)).comp (e : O →+* O')).toAlgebra
  letI : Algebra O' (AdicCompletion (maximalIdeal O) O ⊗[O] L) := ((algebraMap O (AdicCompletion (maximalIdeal O) O ⊗[O] L)).comp (e.symm : O' →+* O)).toAlgebra
  let θ := gRingTransport_equiv e
  have hθ : ∀ a : O, θ (algebraMap O _ a) = algebraMap O' _ (e a) :=
    gRingTransport_equiv_algebraMap e
  have hθ' : ∀ b : O', θ.symm (algebraMap O' _ b) = algebraMap O _ (e.symm b) := fun b => by
    rw [RingEquiv.symm_apply_eq, hθ, RingEquiv.apply_symm_apply]
  let f : AdicCompletion (maximalIdeal O) O →ₐ[O] (AdicCompletion (maximalIdeal O') O' ⊗[O'] L) :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp (θ : _ →+* _)
      commutes' := fun a => by
        simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply,
          RingHom.coe_coe]
        rfl }
  let g : L →ₐ[O] (AdicCompletion (maximalIdeal O') O' ⊗[O'] L) :=
    { toRingHom := (Algebra.TensorProduct.includeRight : L →ₐ[O'] (AdicCompletion (maximalIdeal O') O' ⊗[O'] L)).toRingHom
      commutes' := fun a => by
        simp [RingHom.algebraMap_toAlgebra] }
  let f' : AdicCompletion (maximalIdeal O') O' →ₐ[O'] (AdicCompletion (maximalIdeal O) O ⊗[O] L) :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp (θ.symm : _ →+* _)
      commutes' := fun b => by
        simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply,
          RingHom.coe_coe]
        rfl }
  let g' : L →ₐ[O'] (AdicCompletion (maximalIdeal O) O ⊗[O] L) :=
    { toRingHom := (Algebra.TensorProduct.includeRight : L →ₐ[O] (AdicCompletion (maximalIdeal O) O ⊗[O] L)).toRingHom
      commutes' := fun b => by
        change (Algebra.TensorProduct.includeRight : L →ₐ[O] (AdicCompletion (maximalIdeal O) O ⊗[O] L)) (algebraMap O' L b) =
          algebraMap O (AdicCompletion (maximalIdeal O) O ⊗[O] L) (e.symm b)
        rw [← (Algebra.TensorProduct.includeRight : L →ₐ[O] (AdicCompletion (maximalIdeal O) O ⊗[O] L)).commutes (e.symm b)]
        congr 1
        change algebraMap O' L b = algebraMap O' L (e (e.symm b))
        rw [RingEquiv.apply_symm_apply] }
  let Φ : (AdicCompletion (maximalIdeal O) O ⊗[O] L) →ₐ[O] (AdicCompletion (maximalIdeal O') O' ⊗[O'] L) := Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _
  let Ψ : (AdicCompletion (maximalIdeal O') O' ⊗[O'] L) →ₐ[O'] (AdicCompletion (maximalIdeal O) O ⊗[O] L) := Algebra.TensorProduct.lift f' g' fun _ _ => Commute.all _ _
  refine RingEquiv.ofRingHom (Φ : (AdicCompletion (maximalIdeal O) O ⊗[O] L) →+* (AdicCompletion (maximalIdeal O') O' ⊗[O'] L)) (Ψ : (AdicCompletion (maximalIdeal O') O' ⊗[O'] L) →+* (AdicCompletion (maximalIdeal O) O ⊗[O] L)) ?_ ?_
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a l =>
      change Φ (Ψ (a ⊗ₜ l)) = a ⊗ₜ l
      simp [Φ, Ψ, f, g, f', g', Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [RingHom.id_apply, map_add] at hx hy ⊢; rw [hx, hy]
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a l =>
      change Ψ (Φ (a ⊗ₜ l)) = a ⊗ₜ l
      simp [Φ, Ψ, f, g, f', g', Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [RingHom.id_apply, map_add] at hx hy ⊢; rw [hx, hy]

end Tensor

theorem gRingTransport_condition_ringEquiv {O O' : Type u} [CommRing O] [CommRing O']
    [IsLocalRing O] [IsLocalRing O'] (e : O ≃+* O') (h : GRingTransportCondition O) :
    GRingTransportCondition O' := by
  intro P' _ L _ _ _ _ _
  let P : Ideal O := P'.comap (e : O →+* O')
  have hP : P = P'.comap (e : O →+* O') := rfl
  have : P.IsPrime := Ideal.comap_isPrime _ _
  let _ : Algebra O L := ((algebraMap O' L).comp (e : O →+* O')).toAlgebra
  let ψ : P.ResidueField →+* P'.ResidueField := Ideal.ResidueField.map P P' (e : O →+* O') hP
  let _ : Algebra P.ResidueField L := ((algebraMap P'.ResidueField L).comp ψ).toAlgebra
  have : IsScalarTower O P.ResidueField L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap O' L (e a) = algebraMap P'.ResidueField L (ψ (algebraMap O P.ResidueField a))
    rw [Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply]
    rfl
  have hP' : P' = P.comap (e.symm : O' →+* O) := by
    ext x
    rw [Ideal.mem_comap, hP, Ideal.mem_comap]
    simp
  let ψ' : P'.ResidueField →+* P.ResidueField :=
    Ideal.ResidueField.map P' P (e.symm : O' →+* O) hP'
  have hψψ' : ψ.comp ψ' = RingHom.id _ := by
    refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun b => ?_)
    simp [ψ, ψ']
  have hψ : Function.Surjective ψ := fun y => ⟨ψ' y, congr($hψψ' y)⟩
  let _ : Algebra P.ResidueField P'.ResidueField := ψ.toAlgebra
  have : IsScalarTower P.ResidueField P'.ResidueField L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite P.ResidueField P'.ResidueField := RingHom.Finite.of_surjective ψ hψ
  have : FiniteDimensional P.ResidueField L := Module.Finite.trans P'.ResidueField L
  have hreg := h P L
  exact IsRegularRing.of_ringEquiv (gRingTransport_tensorEquiv e L)

end Excellent

end LargeCharacteristic

end
