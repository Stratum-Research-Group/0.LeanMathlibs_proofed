import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

namespace CompletionBaseChange

variable {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [Algebra A A']
  (hs : Function.Surjective (algebraMap A A'))

include hs in
theorem maximalIdeal_eq_map : maximalIdeal A' = (maximalIdeal A).map (algebraMap A A') := by
  symm
  have hk : RingHom.ker (algebraMap A A') ≤ maximalIdeal A :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  have hmax := Ideal.IsMaximal.map_of_surjective_of_ker_le (f := algebraMap A A') hs hk
  exact IsLocalRing.eq_maximalIdeal hmax

include hs in
theorem maximalIdeal_pow_smul_top_eq_restrictScalars (n : ℕ) :
    ((maximalIdeal A) ^ n • ⊤ : Submodule A A') =
      ((maximalIdeal A') ^ n • ⊤ : Submodule A' A').restrictScalars A := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow, ← maximalIdeal_eq_map hs]
  congr 1
  rw [smul_eq_mul, Ideal.mul_top]

noncomputable def quotientMaximalIdealPowSMulEquiv (n : ℕ) :
    (A' ⧸ ((maximalIdeal A) ^ n • ⊤ : Submodule A A')) ≃ₗ[A]
      (A' ⧸ ((maximalIdeal A') ^ n • ⊤ : Submodule A' A')) :=
  (Submodule.quotEquivOfEq _ _ (maximalIdeal_pow_smul_top_eq_restrictScalars hs n)).trans (Submodule.Quotient.restrictScalarsEquiv A _)

theorem quotientMaximalIdealPowSMulEquiv_mk (n : ℕ) (x : A') :
    quotientMaximalIdealPowSMulEquiv hs n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

theorem quotientMaximalIdealPowSMulEquiv_transitionMap {k n : ℕ} (h : k ≤ n)
    (q : A' ⧸ ((maximalIdeal A) ^ n • ⊤ : Submodule A A')) :
    quotientMaximalIdealPowSMulEquiv hs k (AdicCompletion.transitionMap (maximalIdeal A) A' h q) =
      AdicCompletion.transitionMap (maximalIdeal A') A' h (quotientMaximalIdealPowSMulEquiv hs n q) := by
  induction q using Submodule.Quotient.induction_on
  rfl

noncomputable def adicCompletionEquivCompletion : AdicCompletion (maximalIdeal A) A' ≃ CohenStructureAndGRings.LocalCompletion A' where
  toFun x := ⟨fun n => quotientMaximalIdealPowSMulEquiv hs n (x.val n), fun {k n} h => by rw [← quotientMaximalIdealPowSMulEquiv_transitionMap, x.property h]⟩
  invFun y := ⟨fun n => (quotientMaximalIdealPowSMulEquiv hs n).symm (y.val n), fun {k n} h => (quotientMaximalIdealPowSMulEquiv hs k).injective (by
    rw [quotientMaximalIdealPowSMulEquiv_transitionMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, y.property h])⟩
  left_inv x := by ext n; simp
  right_inv y := by ext n; simp

theorem adicCompletionEquivCompletion_val (x : AdicCompletion (maximalIdeal A) A') (n : ℕ) :
    (adicCompletionEquivCompletion hs x).val n = quotientMaximalIdealPowSMulEquiv hs n (x.val n) := rfl

theorem adicCompletionEquivCompletion_add (x y : AdicCompletion (maximalIdeal A) A') :
    adicCompletionEquivCompletion hs (x + y) = adicCompletionEquivCompletion hs x + adicCompletionEquivCompletion hs y := by
  ext n
  simp only [adicCompletionEquivCompletion_val, AdicCompletion.val_add_apply, map_add]

theorem adicCompletionEquivCompletion_zero : adicCompletionEquivCompletion hs (0 : AdicCompletion (maximalIdeal A) A') = 0 := by
  ext n
  exact map_zero (quotientMaximalIdealPowSMulEquiv hs n)

end CompletionBaseChange

namespace CompletionBaseChange

theorem quotientFactor_evalAlgHom_eq {R : Type u} [CommRing R] (J : Ideal R) {k n : ℕ} (h : k ≤ n)
    (x : AdicCompletion J R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ J n x) =
      AdicCompletion.evalₐ J k x := by
  induction x using AdicCompletion.induction_on with
  | h s =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
    exact AdicCompletion.Ideal.mk_eq_mk J h s

variable {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [Algebra A A']
  (hs : Function.Surjective (algebraMap A A'))

include hs in
theorem maximalIdeal_pow_le_comap_pow (n : ℕ) :
    (maximalIdeal A) ^ n ≤ ((maximalIdeal A') ^ n).comap (Algebra.ofId A A') := by
  intro a ha
  rw [Ideal.mem_comap, maximalIdeal_eq_map hs, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

noncomputable def completionMapToQuotientPow (n : ℕ) : CohenStructureAndGRings.LocalCompletion A →ₐ[A] A' ⧸ (maximalIdeal A') ^ n :=
  (Ideal.quotientMapₐ _ (Algebra.ofId A A') (maximalIdeal_pow_le_comap_pow hs n)).comp
    (AdicCompletion.evalₐ (maximalIdeal A) n)

theorem quotientFactorAlgHom_comp_completionMapToQuotientPow {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle)).comp (completionMapToQuotientPow hs n) = completionMapToQuotientPow hs k := by
  ext x
  simp only [AlgHom.comp_apply, completionMapToQuotientPow]
  rw [← quotientFactor_evalAlgHom_eq _ hle x]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
  rw [← ha]
  rfl

noncomputable def completionMap : CohenStructureAndGRings.LocalCompletion A →ₐ[A] CohenStructureAndGRings.LocalCompletion A' :=
  AdicCompletion.liftAlgHom (maximalIdeal A') (completionMapToQuotientPow hs) (fun hle => quotientFactorAlgHom_comp_completionMapToQuotientPow hs hle)

theorem completionMap_val (x : CohenStructureAndGRings.LocalCompletion A) (n : ℕ) (a : A)
    (ha : x.val n = Submodule.Quotient.mk a) :
    (completionMap hs x).val n = Submodule.Quotient.mk (algebraMap A A' a) := by
  have hle : (maximalIdeal A) ^ n • (⊤ : Ideal A) ≤ (maximalIdeal A) ^ n :=
    le_of_eq (by rw [smul_eq_mul, Ideal.mul_top])
  have hle' : (maximalIdeal A') ^ n ≤ (maximalIdeal A') ^ n • (⊤ : Ideal A') :=
    le_of_eq (by rw [smul_eq_mul, Ideal.mul_top])
  have h1 : AdicCompletion.evalₐ (maximalIdeal A) n x = Ideal.Quotient.mk _ a := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ _ x hle]
    change Ideal.Quotient.factor hle (x.val n) = _
    rw [ha]
    rfl
  have h2 := AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal A') (completionMap hs x) hle'
  change AdicCompletion.eval _ _ n (completionMap hs x) = _
  rw [← h2, completionMap, AdicCompletion.evalₐ_liftAlgHom]
  simp only [completionMapToQuotientPow, AlgHom.comp_apply, h1]
  rfl

end CompletionBaseChange

namespace CompletionBaseChange

variable {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] [Algebra A A']
  (hs : Function.Surjective (algebraMap A A'))

theorem isScalarTower_localCompletion : IsScalarTower A A' (CohenStructureAndGRings.LocalCompletion A') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

attribute [local instance] isScalarTower_localCompletion

noncomputable def tensorCompletionAlgHom : A' ⊗[A] CohenStructureAndGRings.LocalCompletion A →ₐ[A'] CohenStructureAndGRings.LocalCompletion A' :=
  Algebra.TensorProduct.lift (Algebra.ofId A' (CohenStructureAndGRings.LocalCompletion A')) (completionMap hs) (fun _ _ => Commute.all _ _)

theorem tensorCompletionAlgHom_apply (t : A' ⊗[A] CohenStructureAndGRings.LocalCompletion A) :
    tensorCompletionAlgHom hs t = adicCompletionEquivCompletion hs (AdicCompletion.ofTensorProduct (maximalIdeal A) A'
      (TensorProduct.comm A A' (CohenStructureAndGRings.LocalCompletion A) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, adicCompletionEquivCompletion_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, adicCompletionEquivCompletion_add, hx, hy]
  | tmul b x =>
    rw [tensorCompletionAlgHom, Algebra.TensorProduct.lift_tmul, TensorProduct.comm_tmul,
      AdicCompletion.ofTensorProduct_tmul]
    ext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    rw [adicCompletionEquivCompletion_val, AdicCompletion.val_mul, completionMap_val hs x n a ha.symm, AdicCompletion.smul_eval, ← ha]
    change Submodule.Quotient.mk b * Submodule.Quotient.mk (algebraMap A A' a) =
      Submodule.Quotient.mk (a • b)
    have hab : a • b = b * algebraMap A A' a := by rw [Algebra.smul_def, mul_comm]
    rw [hab]
    rfl

theorem tensorCompletionAlgHom_bijective [IsNoetherianRing A] : Function.Bijective (tensorCompletionAlgHom hs) := by
  have hfin : Module.Finite A A' := Module.Finite.of_surjective (Algebra.linearMap A A') hs
  have h : ⇑(tensorCompletionAlgHom hs) = adicCompletionEquivCompletion hs ∘ AdicCompletion.ofTensorProduct (maximalIdeal A) A' ∘
      TensorProduct.comm A A' (CohenStructureAndGRings.LocalCompletion A) := funext (tensorCompletionAlgHom_apply hs)
  rw [h]
  exact (adicCompletionEquivCompletion hs).bijective.comp
    ((AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian _ _).comp
      (TensorProduct.comm A A' (CohenStructureAndGRings.LocalCompletion A)).bijective)

noncomputable def tensorCompletionEquiv [IsNoetherianRing A] : A' ⊗[A] CohenStructureAndGRings.LocalCompletion A ≃ₐ[A'] CohenStructureAndGRings.LocalCompletion A' :=
  AlgEquiv.ofBijective (tensorCompletionAlgHom hs) (tensorCompletionAlgHom_bijective hs)

noncomputable def completionTensorBaseChangeEquiv [IsNoetherianRing A] (K : Type u) [CommRing K] [Algebra A K] [Algebra A' K]
    [IsScalarTower A A' K] : CohenStructureAndGRings.LocalCompletion A' ⊗[A'] K ≃+* CohenStructureAndGRings.LocalCompletion A ⊗[A] K :=
  (Algebra.TensorProduct.comm A' (CohenStructureAndGRings.LocalCompletion A') K).toRingEquiv.trans <|
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[A'] K) (tensorCompletionEquiv hs).symm).toRingEquiv.trans <|
  (Algebra.TensorProduct.cancelBaseChange (R := A) (S := A') A' K (CohenStructureAndGRings.LocalCompletion A)).toRingEquiv.trans <|
  (Algebra.TensorProduct.comm A K (CohenStructureAndGRings.LocalCompletion A)).toRingEquiv

end CompletionBaseChange

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
