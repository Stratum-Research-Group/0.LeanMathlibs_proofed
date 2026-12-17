import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.Dilatation
namespace Desingularization.FunctorialResolution.DilatationSmoothness

open scoped TensorProduct

noncomputable section

universe u v

section

variable {A A' : Type*} [CommRing A] [CommRing A']

abbrev parameterInvPow (T : A) (n : ℕ) : Localization.Away T := IsLocalization.Away.invSelf T ^ n

abbrev dilatation (T : A) (n : ℕ) (I : Ideal A) : Subalgebra A (Localization.Away T) :=
  Desingularization.FunctorialResolution.FormalTubes.dilatation T I n

lemma generator_mul_parameterInvPow_mem_dilatation (T : A) (n : ℕ) (I : Ideal A) {a : A} (ha : a ∈ I) :
    algebraMap A _ a * parameterInvPow T n ∈ dilatation T n I := by
  exact Algebra.subset_adjoin ⟨a, ha, rfl⟩

lemma parameter_pow_mul_parameterInvPow (T : A) (n : ℕ) : algebraMap A (Localization.Away T) T ^ n * parameterInvPow T n = 1 := by
  rw [parameterInvPow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]

def dilatationIdeal (T : A) (n : ℕ) (S : Subring (Localization.Away T))
    (hS : ∀ a : A, algebraMap A _ a ∈ S) : Ideal A where
  carrier := {x | algebraMap A _ x * parameterInvPow T n ∈ S}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add, add_mul] at *
    exact S.add_mem hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc] at *
    exact S.mul_mem (hS c) hx

lemma mem_dilatationIdeal (T : A) (n : ℕ) (S : Subring (Localization.Away T))
    (hS : ∀ a : A, algebraMap A _ a ∈ S) (x : A) :
    x ∈ dilatationIdeal T n S hS ↔ algebraMap A _ x * parameterInvPow T n ∈ S := by
  exact Iff.rfl

lemma dilatation_le (T : A) (n : ℕ) (I : Ideal A) (S : Subring (Localization.Away T))
    (hS : ∀ a : A, algebraMap A _ a ∈ S) (hI : I ≤ dilatationIdeal T n S hS) {x : Localization.Away T}
    (hx : x ∈ dilatation T n I) : x ∈ S := by
  let S' : Subalgebra A (Localization.Away T) := { S with algebraMap_mem' := hS }
  have hgen : {x | ∃ w ∈ I, x = algebraMap A (Localization.Away T) w *
      IsLocalization.Away.invSelf T ^ n} ⊆ (S' : Set (Localization.Away T)) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (mem_dilatationIdeal T n S hS w).1 (hI hw)
  exact Algebra.adjoin_le hgen hx

lemma awayMap_algebraMap (φ : A →+* A') (T : A) (a : A) :
    Localization.awayMap φ T (algebraMap A _ a) = algebraMap A' (Localization.Away (φ T)) (φ a) := by
  simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

lemma awayMap_invSelf (φ : A →+* A') (T : A) :
    Localization.awayMap φ T (IsLocalization.Away.invSelf T) = IsLocalization.Away.invSelf (φ T) := by
  have h1 := congrArg (Localization.awayMap φ T)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away T) T)
  rw [map_mul, awayMap_algebraMap, map_one] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := Localization.Away (φ T)) (φ T)
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (φ T)) (φ T)).mul_left_cancel
    (h1.trans h2.symm)

lemma awayMap_mem_dilatation (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A) (I' : Ideal A')
    (h : I ≤ I'.comap φ) {x : Localization.Away T} (hx : x ∈ dilatation T n I) :
    Localization.awayMap φ T x ∈ dilatation (φ T) n I' := by
  unfold dilatation Desingularization.FunctorialResolution.FormalTubes.dilatation at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    rw [map_mul, map_pow, awayMap_algebraMap, awayMap_invSelf]
    exact generator_mul_parameterInvPow_mem_dilatation (φ T) n I' (h hw)
  | algebraMap r =>
    rw [awayMap_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Subalgebra.add_mem _ hy hz
  | mul y z _ _ hy hz =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hy hz

def dilatationMap (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A) (I' : Ideal A') (h : I ≤ I'.comap φ) :
    dilatation T n I →+* dilatation (φ T) n I' :=
  ((Localization.awayMap φ T).comp (dilatation T n I).val.toRingHom).codRestrict (dilatation (φ T) n I')
    (fun x => awayMap_mem_dilatation φ T n I I' h x.2)

lemma lift_vanishes_on_span_pow {k : Type*} [Field k] (σ : Polynomial k →+* A) (n : ℕ) (I : Ideal A)
    (hn : σ Polynomial.X ^ n ∈ I) :
    ∀ a ∈ Ideal.span {(Polynomial.X : Polynomial k) ^ n}, ((Ideal.Quotient.mk I).comp σ) a = 0 := by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  simp only [RingHom.comp_apply, map_mul]
  rw [show σ (Polynomial.X ^ n) = σ Polynomial.X ^ n from map_pow _ _ _,
    Ideal.Quotient.eq_zero_iff_mem.2 hn, mul_zero]

end

lemma mvPolynomial_C_mem_nonZeroDivisors {R σ : Type*} [CommRing R] {T : R} (hT : T ∈ nonZeroDivisors R) :
    (MvPolynomial.C T : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ p : MvPolynomial σ R, MvPolynomial.C T * p = 0 → p = 0 := by
    intro p hp
    ext m
    have h := congrArg (MvPolynomial.coeff m) hp
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply] at h
    rw [MvPolynomial.coeff_zero_apply]
    exact (mem_nonZeroDivisors_iff.1 hT).1 _ h
  exact mem_nonZeroDivisors_iff.2 ⟨key, fun p hp => key p (by rwa [mul_comm])⟩

section

variable {A : Type u} [CommRing A] (T : A) (n : ℕ) (I : Ideal A) (A' : Type v) [CommRing A'] [Algebra A A']

def awayBaseChangeMap : Localization.Away T →ₐ[A] Localization.Away (algebraMap A A' T) :=
  { Localization.awayMap (algebraMap A A') T with
    commutes' := fun p => by
      show Localization.awayMap _ _ (algebraMap _ _ p) = _
      rw [awayMap_algebraMap, IsScalarTower.algebraMap_apply A A' (Localization.Away (algebraMap A A' T))] }

lemma awayBaseChangeMap_apply (x : Localization.Away T) :
    awayBaseChangeMap T A' x = Localization.awayMap (algebraMap A A') T x := rfl

abbrev awayAlgebraMap : A' →ₐ[A] Localization.Away (algebraMap A A' T) :=
  IsScalarTower.toAlgHom A A' (Localization.Away (algebraMap A A' T))

def dilatationTensorLift : dilatation T n I ⊗[A] A' →ₐ[A] Localization.Away (algebraMap A A' T) :=
  Algebra.TensorProduct.productMap ((awayBaseChangeMap T A').comp (dilatation T n I).val) (awayAlgebraMap T A')

def awayTensorMap : Localization.Away T ⊗[A] A' →ₐ[A] Localization.Away (algebraMap A A' T) :=
  Algebra.TensorProduct.productMap (awayBaseChangeMap T A') (awayAlgebraMap T A')

def dilatationTensorInclusion : dilatation T n I ⊗[A] A' →ₐ[A] Localization.Away T ⊗[A] A' :=
  Algebra.TensorProduct.map (dilatation T n I).val (AlgHom.id A A')

lemma dilatationTensorLift_eq_comp : dilatationTensorLift T n I A' = (awayTensorMap T A').comp (dilatationTensorInclusion T n I A') := by
  ext x <;> simp [dilatationTensorLift, awayTensorMap, dilatationTensorInclusion]

lemma dilatationTensorInclusion_injective [Module.Flat A A'] : Function.Injective (dilatationTensorInclusion T n I A') := by
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := A')
    (dilatation T n I).val.toLinearMap Subtype.val_injective

lemma awayTensorMap_injective : Function.Injective (awayTensorMap T A') := by
  have hunit : IsUnit ((Algebra.TensorProduct.includeRight :
      A' →ₐ[A] Localization.Away T ⊗[A] A') (algebraMap A A' T)) := by
    rw [AlgHom.commutes, ← (Algebra.TensorProduct.includeLeft :
      Localization.Away T →ₐ[A] Localization.Away T ⊗[A] A').commutes]
    exact (IsLocalization.Away.algebraMap_isUnit T).map _
  let g : Localization.Away (algebraMap A A' T) →+* Localization.Away T ⊗[A] A' :=
    IsLocalization.Away.lift (algebraMap A A' T) hunit
  have hgA : ∀ e : A', g (algebraMap A' _ e) = 1 ⊗ₜ e := fun e =>
    IsLocalization.Away.lift_eq _ hunit e
  have hL : g.comp (Localization.awayMap (algebraMap A A') T) =
      (Algebra.TensorProduct.includeLeft :
        Localization.Away T →ₐ[A] Localization.Away T ⊗[A] A').toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers T)
    ext a
    simp only [RingHom.comp_apply, awayMap_algebraMap, hgA, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply]
    have e1 := (Algebra.TensorProduct.includeRight :
      A' →ₐ[A] Localization.Away T ⊗[A] A').commutes a
    have e2 := (Algebra.TensorProduct.includeLeft :
      Localization.Away T →ₐ[A] Localization.Away T ⊗[A] A').commutes a
    simp only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply] at e1 e2
    rw [e1, e2]
  have hg : ∀ z, g (awayTensorMap T A' z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul l e =>
      rw [awayTensorMap, Algebra.TensorProduct.productMap_apply_tmul, map_mul,
        awayBaseChangeMap_apply, ← RingHom.comp_apply, hL]
      simp [hgA]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y h
  rw [← hg x, ← hg y, h]

private lemma dilatationTensorLift_tmul_aux (a : dilatation T n I) (e : A') :
    dilatationTensorLift T n I A' (a ⊗ₜ e) =
      awayBaseChangeMap T A' a.1 * algebraMap A' (Localization.Away (algebraMap A A' T)) e := by
  simp [dilatationTensorLift]

lemma dilatationTensorLift_mem (x : dilatation T n I ⊗[A] A') :
    dilatationTensorLift T n I A' x ∈ dilatation (algebraMap A A' T) n (I.map (algebraMap A A')) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | tmul a e =>
    rw [dilatationTensorLift_tmul_aux]
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ e)
    exact awayMap_mem_dilatation (algebraMap A A') T n I _ Ideal.le_comap_map a.2
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy

lemma dilatationTensorLift_tmul (a : dilatation T n I) (e : A') :
    dilatationTensorLift T n I A' (a ⊗ₜ e) = awayBaseChangeMap T A' a.1 * algebraMap A' (Localization.Away (algebraMap A A' T)) e := by
  exact dilatationTensorLift_tmul_aux T n I A' a e

lemma exists_dilatationTensorLift_eq {y : Localization.Away (algebraMap A A' T)}
    (hy : y ∈ dilatation (algebraMap A A' T) n (I.map (algebraMap A A'))) : ∃ x, dilatationTensorLift T n I A' x = y := by
  have hS : ∀ e : A', algebraMap A' (Localization.Away (algebraMap A A' T)) e ∈
      (dilatationTensorLift T n I A').range.toSubring := fun e =>
    Subalgebra.mem_toSubring.2 ((AlgHom.mem_range _).2 ⟨1 ⊗ₜ e, by simp [dilatationTensorLift_tmul_aux]⟩)
  have hI : I.map (algebraMap A A') ≤ dilatationIdeal (algebraMap A A' T) n _ hS := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_dilatationIdeal]
    refine Subalgebra.mem_toSubring.2 ((AlgHom.mem_range _).2
      ⟨⟨algebraMap A _ a * parameterInvPow T n,
        generator_mul_parameterInvPow_mem_dilatation T n I ha⟩ ⊗ₜ 1, ?_⟩)
    simp only [dilatationTensorLift_tmul_aux, map_one, mul_one, awayBaseChangeMap_apply, map_mul,
      map_pow, awayMap_algebraMap, awayMap_invSelf, parameterInvPow]
  exact (AlgHom.mem_range _).1 (Subalgebra.mem_toSubring.1 (dilatation_le _ n _ _ hS hI hy))

def dilatationBaseChangeMap : dilatation T n I ⊗[A] A' →ₐ[A] dilatation (algebraMap A A' T) n (I.map (algebraMap A A')) where
  toRingHom := (dilatationTensorLift T n I A').toRingHom.codRestrict _ (dilatationTensorLift_mem T n I A')
  commutes' r := Subtype.ext ((dilatationTensorLift T n I A').commutes r)

lemma dilatationBaseChangeMap_tmul (a : dilatation T n I) (e : A') :
    (dilatationBaseChangeMap T n I A' (a ⊗ₜ e)).1 =
      Localization.awayMap (algebraMap A A') T a.1 * algebraMap A' _ e := by
  exact dilatationTensorLift_tmul_aux T n I A' a e

lemma dilatationBaseChangeMap_bijective [Module.Flat A A'] : Function.Bijective (dilatationBaseChangeMap T n I A') := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have h' : dilatationTensorLift T n I A' x = dilatationTensorLift T n I A' y :=
      congrArg Subtype.val h
    rw [dilatationTensorLift_eq_comp] at h'
    exact dilatationTensorInclusion_injective T n I A' (awayTensorMap_injective T A' h')
  · obtain ⟨x, hx⟩ := exists_dilatationTensorLift_eq T n I A' y.2
    exact ⟨x, Subtype.ext hx⟩

def dilatationBaseChange [Module.Flat A A'] :
    dilatation T n I ⊗[A] A' ≃ₐ[A] dilatation (algebraMap A A' T) n (I.map (algebraMap A A')) :=
  AlgEquiv.ofBijective _ (dilatationBaseChangeMap_bijective T n I A')

end

section

variable (R : Type u) [CommRing R] (T : R) (n : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]

abbrev PolynomialModel := MvPolynomial (ι ⊕ κ) R

abbrev PolynomialModelAway := Localization.Away (MvPolynomial.C T : PolynomialModel R ι κ)

def modelIdeal : Ideal (PolynomialModel R ι κ) :=
  Ideal.span (Set.range fun k => (MvPolynomial.X (Sum.inr k) : PolynomialModel R ι κ)) ⊔
    Ideal.span {MvPolynomial.C T ^ n}

def evalAway : PolynomialModel R ι κ →ₐ[R] PolynomialModelAway R T ι κ :=
  MvPolynomial.aeval (Sum.elim (fun i => algebraMap (PolynomialModel R ι κ) _ (MvPolynomial.X (Sum.inl i)))
    (fun k => algebraMap (PolynomialModel R ι κ) _ (MvPolynomial.X (Sum.inr k)) * parameterInvPow _ n))

def parameterSubstitution : PolynomialModel R ι κ →ₐ[R] PolynomialModel R ι κ :=
  MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
    (fun k => MvPolynomial.C (T ^ n) * MvPolynomial.X (Sum.inr k)))

lemma algebraMap_pow_mul_parameterInvPow : algebraMap R (PolynomialModelAway R T ι κ) (T ^ n) * parameterInvPow (MvPolynomial.C T : PolynomialModel R ι κ) n = 1 := by
  rw [IsScalarTower.algebraMap_apply R (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ),
    MvPolynomial.algebraMap_eq, map_pow, map_pow]
  exact parameter_pow_mul_parameterInvPow _ n

lemma evalAway_parameterSubstitution (p : PolynomialModel R ι κ) : evalAway R T n ι κ (parameterSubstitution R T n ι κ p) = algebraMap (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ) p := by
  have h : (evalAway R T n ι κ).comp (parameterSubstitution R T n ι κ) =
      IsScalarTower.toAlgHom R (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ) := by
    apply MvPolynomial.algHom_ext
    rintro (i | k)
    · simp [evalAway, parameterSubstitution]
    · simp only [AlgHom.comp_apply, parameterSubstitution, evalAway, MvPolynomial.aeval_X,
        Sum.elim_inr, map_mul, MvPolynomial.aeval_C, IsScalarTower.toAlgHom_apply]
      rw [mul_left_comm, algebraMap_pow_mul_parameterInvPow, mul_one]
  exact AlgHom.congr_fun h p

lemma parameterSubstitution_C : parameterSubstitution R T n ι κ (MvPolynomial.C T) = MvPolynomial.C T := by
  simp [parameterSubstitution]

lemma evalAway_injective (hT : T ∈ nonZeroDivisors R) : Function.Injective (evalAway R T n ι κ) := by
  have hinj : Function.Injective
      (algebraMap (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ)) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 (mvPolynomial_C_mem_nonZeroDivisors (σ := ι ⊕ κ) hT))
  have hunit : IsUnit (((algebraMap (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ)).comp
      (parameterSubstitution R T n ι κ).toRingHom) (MvPolynomial.C T)) := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, parameterSubstitution_C]
    exact IsLocalization.Away.algebraMap_isUnit _
  let Φ : PolynomialModelAway R T ι κ →+* PolynomialModelAway R T ι κ :=
    IsLocalization.Away.lift (MvPolynomial.C T) hunit
  have hΦ : ∀ p : PolynomialModel R ι κ, Φ (algebraMap _ _ p) =
      algebraMap (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ)
        (parameterSubstitution R T n ι κ p) := fun p =>
    IsLocalization.Away.lift_eq _ hunit p
  have hinv : Φ (algebraMap (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ) (MvPolynomial.C T)) *
      Φ (IsLocalization.Away.invSelf (MvPolynomial.C T : PolynomialModel R ι κ)) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [hΦ, parameterSubstitution_C] at hinv
  have key : Φ.comp (evalAway R T n ι κ).toRingHom =
      algebraMap (PolynomialModel R ι κ) (PolynomialModelAway R T ι κ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalAway,
        MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply R (PolynomialModel R ι κ), MvPolynomial.algebraMap_eq, hΦ,
        parameterSubstitution, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    · rintro (i | k)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalAway,
          MvPolynomial.aeval_X, Sum.elim_inl, hΦ]
        simp [parameterSubstitution]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalAway,
          MvPolynomial.aeval_X, Sum.elim_inr, map_mul, map_pow, hΦ]
        simp only [parameterSubstitution, MvPolynomial.aeval_X, Sum.elim_inr, map_mul,
          MvPolynomial.C_pow, map_pow]
        rw [mul_comm (algebraMap _ _ (MvPolynomial.C T) ^ n), mul_assoc, ← mul_pow, hinv, one_pow,
          mul_one]
  intro p q h
  apply hinj
  rw [← RingHom.congr_fun key p, ← RingHom.congr_fun key q]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h]

abbrev polynomialDilatation := dilatation (MvPolynomial.C T : PolynomialModel R ι κ) n (modelIdeal R T n ι κ)

lemma evalAway_mem (p : PolynomialModel R ι κ) : evalAway R T n ι κ p ∈ polynomialDilatation R T n ι κ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [evalAway, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R (PolynomialModel R ι κ)]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rcases i with i | k
    · simp only [evalAway, MvPolynomial.aeval_X, Sum.elim_inl]
      exact Subalgebra.algebraMap_mem _ _
    · simp only [evalAway, MvPolynomial.aeval_X, Sum.elim_inr]
      exact generator_mul_parameterInvPow_mem_dilatation _ n _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩))

def toPolynomialDilatation : PolynomialModel R ι κ →ₐ[R] polynomialDilatation R T n ι κ where
  toFun p := ⟨evalAway R T n ι κ p, evalAway_mem R T n ι κ p⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)
  commutes' r := Subtype.ext ((evalAway R T n ι κ).commutes r)

lemma toPolynomialDilatation_bijective (hT : T ∈ nonZeroDivisors R) : Function.Bijective (toPolynomialDilatation R T n ι κ) := by
  refine ⟨fun p q h => evalAway_injective R T n ι κ hT (congrArg Subtype.val h), ?_⟩
  rintro ⟨y, hy⟩
  have hS : ∀ a : PolynomialModel R ι κ,
      algebraMap _ (PolynomialModelAway R T ι κ) a ∈ (evalAway R T n ι κ).range.toSubring :=
    fun a => Subalgebra.mem_toSubring.2
      ((AlgHom.mem_range _).2 ⟨_, evalAway_parameterSubstitution R T n ι κ a⟩)
  have hI : modelIdeal R T n ι κ ≤ dilatationIdeal (MvPolynomial.C T) n _ hS := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, mem_dilatationIdeal]
      exact Subalgebra.mem_toSubring.2 ((AlgHom.mem_range _).2 ⟨MvPolynomial.X (Sum.inr k), by simp [evalAway]⟩)
    · rintro _ rfl
      rw [SetLike.mem_coe, mem_dilatationIdeal, map_pow, parameter_pow_mul_parameterInvPow]
      exact Subring.one_mem _
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (Subalgebra.mem_toSubring.1 (dilatation_le _ n _ _ hS hI hy))
  exact ⟨p, Subtype.ext hp⟩

instance instSmoothPolynomialModel : Algebra.Smooth R (PolynomialModel R ι κ) := {}

lemma smooth_polynomialDilatation (hT : T ∈ nonZeroDivisors R) : Algebra.Smooth R (polynomialDilatation R T n ι κ) := by
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective _ (toPolynomialDilatation_bijective R T n ι κ hT))

theorem dilatation_smooth_of_etale (hT : T ∈ nonZeroDivisors R) (E : Type v) [CommRing E]
    [Algebra (PolynomialModel R ι κ) E] [Algebra R E] [IsScalarTower R (PolynomialModel R ι κ) E]
    [Algebra.Etale (PolynomialModel R ι κ) E] :
    Algebra.Smooth R (dilatation (algebraMap (PolynomialModel R ι κ) E (MvPolynomial.C T)) n
      ((modelIdeal R T n ι κ).map (algebraMap (PolynomialModel R ι κ) E))) := by
  have : Algebra.Smooth R (polynomialDilatation R T n ι κ) := smooth_polynomialDilatation R T n ι κ hT
  have : Algebra.Smooth R (polynomialDilatation R T n ι κ ⊗[PolynomialModel R ι κ] E) :=
    Algebra.Smooth.comp R (polynomialDilatation R T n ι κ) _
  exact Algebra.Smooth.of_equiv
    ((dilatationBaseChange (MvPolynomial.C T : PolynomialModel R ι κ) n (modelIdeal R T n ι κ) E).restrictScalars R)

end

end

end Desingularization.FunctorialResolution.DilatationSmoothness
