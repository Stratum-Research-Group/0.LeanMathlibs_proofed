import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.Defs
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

attribute [local irreducible] Desingularization.FunctorialResolution.FormalTubes.dilatation

lemma constant_mem_nonZeroDivisors {R σ : Type*} [CommRing R] {T : R} (hT : T ∈ nonZeroDivisors R) :
    (C T : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun p hp => ?_, fun p hp => ?_⟩
  · ext m
    have hm := congrArg (coeff m) hp
    rw [coeff_C_mul, MvPolynomial.coeff_zero_apply] at hm
    rw [MvPolynomial.coeff_zero_apply]
    exact (mem_nonZeroDivisors_iff.mp hT).1 _ hm
  · ext m
    have hm := congrArg (coeff m) hp
    rw [mul_comm, coeff_C_mul, MvPolynomial.coeff_zero_apply] at hm
    rw [MvPolynomial.coeff_zero_apply]
    exact (mem_nonZeroDivisors_iff.mp hT).1 _ hm

lemma cancel_of_mem_nonZeroDivisors {R : Type*} [CommRing R] {r a b : R} (hr : r ∈ nonZeroDivisors R)
    (e : r * a = r * b) : a = b := by
  exact (mul_cancel_left_mem_nonZeroDivisors hr).mp e

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

def dilatedGenerator (h : MvPolynomial (Fin D.numBaseVars) k) (l : Fin D.numBaseVars) : D.dilatedSubring h :=
  ⟨algebraMap (D.BaseLocalization h) (Localization.Away (D.toBaseLocalization h (D.localizedParameter h)))
      (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (X (Sum.inl l) - C (D.baseMap (X l)))) *
      IsLocalization.Away.invSelf (D.toBaseLocalization h (D.localizedParameter h)) ^ D.exponent,
    generator_mem_dilatation _ _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩)))⟩

lemma parameter_pow_mul_dilatedGenerator (h : MvPolynomial (Fin D.numBaseVars) k) (l : Fin D.numBaseVars) :
    algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (D.toBaseLocalization h (D.localizedParameter h)) ^ D.exponent * D.dilatedGenerator h l =
      algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (X (Sum.inl l) - C (D.baseMap (X l)))) := by
  apply Subtype.ext
  change (algebraMap (D.BaseLocalization h) (Localization.Away (D.toBaseLocalization h (D.localizedParameter h)))
      (D.toBaseLocalization h (D.localizedParameter h))) ^ D.exponent *
      (algebraMap (D.BaseLocalization h) (Localization.Away (D.toBaseLocalization h (D.localizedParameter h)))
        (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (X (Sum.inl l) - C (D.baseMap (X l)))) *
      IsLocalization.Away.invSelf (D.toBaseLocalization h (D.localizedParameter h)) ^ D.exponent) = _
  rw [mul_comm, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf,
    one_pow, mul_one]
  rfl

def ambientToPolynomial (h : MvPolynomial (Fin D.numBaseVars) k) : D.TargetPolynomialRing →+* MvPolynomial (Fin D.numFiberVars) (D.dilatedSubring h) :=
  eval₂Hom (C.comp ((algebraMap (D.BaseLocalization h) (D.dilatedSubring h)).comp ((algebraMap D.BasePolynomialRing (D.BaseLocalization h)).comp C)))
    (fun v => Option.elim v (C (algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (D.toBaseLocalization h (D.localizedParameter h))))
      (Sum.elim (fun l => C (D.dilatedGenerator h l)) X))

set_option maxHeartbeats 4000000 in
lemma ambientToPolynomial_basePolynomialToTarget (h : MvPolynomial (Fin D.numBaseVars) k) (z : D.BasePolynomialRing) :
    D.ambientToPolynomial h (D.basePolynomialToTarget z) = C (algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) z)) := by
  have H : (D.ambientToPolynomial h).comp D.basePolynomialToTarget =
      C.comp ((algebraMap (D.BaseLocalization h) (D.dilatedSubring h)).comp
        (algebraMap D.BasePolynomialRing (D.BaseLocalization h))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, basePolynomialToTarget, ambientToPolynomial, eval₂Hom_C]
    · rcases v with l | u
      · have key := D.parameter_pow_mul_dilatedGenerator h l
        simp only [RingHom.coe_comp, Function.comp_apply, basePolynomialToTarget, ambientToPolynomial,
          eval₂Hom_X', Sum.elim_inl, map_add, map_mul, map_pow, eval₂Hom_C, Option.elim]
        rw [← C_pow, ← C_mul, key, map_sub, map_sub, ← C_add]
        congr 1
        ring
      · rcases u with ⟨⟩
        simp only [RingHom.coe_comp, Function.comp_apply, basePolynomialToTarget, ambientToPolynomial,
          eval₂Hom_X', Sum.elim_inr, Option.elim]
        exact congrArg (fun w : D.BaseLocalization h =>
          (C (algebraMap (D.BaseLocalization h) (D.dilatedSubring h) w) :
            MvPolynomial (Fin D.numFiberVars) (D.dilatedSubring h))) (D.toBaseLocalization_localizedParameter h)
  exact RingHom.congr_fun H z

lemma ambientToPolynomial_parameterSubstitution (h : MvPolynomial (Fin D.numBaseVars) k) (p : D.ParameterPolynomialRing) :
    D.ambientToPolynomial h (D.parameterSubstitution p) = C (algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (D.baseChange p))) := by
  rw [← D.basePolynomialToTarget_baseChange, ambientToPolynomial_basePolynomialToTarget]

def targetToPolynomial (h : MvPolynomial (Fin D.numBaseVars) k) : D.TargetLocalization h →+* MvPolynomial (Fin D.numFiberVars) (D.dilatedSubring h) :=
  IsLocalization.Away.lift (D.parameterSubstitution (D.localizingPolynomial h)) (g := D.ambientToPolynomial h) (by
    rw [ambientToPolynomial_parameterSubstitution]
    exact ((IsLocalization.Away.algebraMap_isUnit _).map _).map _)

lemma targetToPolynomial_algebraMap (h : MvPolynomial (Fin D.numBaseVars) k) (z : D.TargetPolynomialRing) :
    D.targetToPolynomial h (algebraMap D.TargetPolynomialRing (D.TargetLocalization h) z) = D.ambientToPolynomial h z := by
  exact IsLocalization.lift_eq _ _

lemma dilatedToTarget_dilatedGenerator (h : MvPolynomial (Fin D.numBaseVars) k) (l : Fin D.numBaseVars) :
    D.dilatedToTarget h (D.dilatedGenerator h l) = algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (X (some (Sum.inl l))) := by
  have hpar : (algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (X none)) ^ D.exponent ∈
      nonZeroDivisors (D.TargetLocalization h) :=
    pow_mem (D.parameter_mem_nonZeroDivisors_target h) _
  refine cancel_of_mem_nonZeroDivisors hpar ?_
  have key := congrArg (D.dilatedToTarget h) (D.parameter_pow_mul_dilatedGenerator h l)
  rw [map_mul, map_pow, dilatedToTarget_algebraMap, dilatedToTarget_algebraMap, baseToTarget_localizedParameter,
    baseToTarget_algebraMap, basePolynomialToTarget_generator] at key
  rw [key, map_mul, map_pow]

lemma polynomialToTarget_comp_targetToPolynomial (h : MvPolynomial (Fin D.numBaseVars) k) : (D.polynomialToTarget h).comp (D.targetToPolynomial h) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (D.parameterSubstitution (D.localizingPolynomial h)))
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
  · simp only [RingHom.comp_apply, RingHom.id_apply, targetToPolynomial_algebraMap]
    rw [show (C a : D.TargetPolynomialRing) = D.basePolynomialToTarget (C a) from (eval₂Hom_C _ _ _).symm,
      ambientToPolynomial_basePolynomialToTarget]
    simp only [polynomialToTarget, eval₂Hom_C, dilatedToTarget_algebraMap, baseToTarget_algebraMap]
  · rcases v with _ | (l | j)
    · simp only [RingHom.comp_apply, RingHom.id_apply, targetToPolynomial_algebraMap, ambientToPolynomial,
        eval₂Hom_X', Option.elim, polynomialToTarget, eval₂Hom_C, dilatedToTarget_algebraMap,
        baseToTarget_localizedParameter]
    · simp only [RingHom.comp_apply, RingHom.id_apply, targetToPolynomial_algebraMap, ambientToPolynomial,
        eval₂Hom_X', Option.elim, Sum.elim_inl, polynomialToTarget, eval₂Hom_C, dilatedToTarget_dilatedGenerator]
    · simp only [RingHom.comp_apply, RingHom.id_apply, targetToPolynomial_algebraMap, ambientToPolynomial,
        eval₂Hom_X', Option.elim, Sum.elim_inr, polynomialToTarget]

private theorem eq_of_pow_mul_mem_range {B S P : Type*} [CommRing B] [CommRing S] [CommRing P]
    (ι : B →+* S) (ψ φ : S →+* P) (t : B) (ht : φ (ι t) ∈ nonZeroDivisors P)
    (hx : ∀ x : S, ∃ (n : ℕ) (a : B), ι t ^ n * x = ι a) (hι : ψ.comp ι = φ.comp ι) : ψ = φ := by
  ext x
  obtain ⟨n, a, hna⟩ := hx x
  have e := congrArg ψ hna
  have e' := congrArg φ hna
  rw [map_mul, map_pow] at e e'
  have h1 : ψ (ι t) = φ (ι t) := RingHom.congr_fun hι t
  have h2 : ψ (ι a) = φ (ι a) := RingHom.congr_fun hι a
  rw [h1, h2, ← e'] at e
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem ht n)).mp e

lemma targetToPolynomial_comp_polynomialToTarget (h : MvPolynomial (Fin D.numBaseVars) k) : (D.targetToPolynomial h).comp (D.polynomialToTarget h) = RingHom.id _ := by
  have hbase : (D.targetToPolynomial h).comp (D.baseToTarget h) =
      C.comp (algebraMap (D.BaseLocalization h) (D.dilatedSubring h)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (D.baseChange (D.localizingPolynomial h)))
    refine RingHom.ext fun z => ?_
    simp only [RingHom.comp_apply, baseToTarget_algebraMap, targetToPolynomial_algebraMap,
      ambientToPolynomial_basePolynomialToTarget]
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (D.toBaseLocalization h (D.localizedParameter h)))
    (D.toBaseLocalization h (D.localizedParameter h))
  have htnz : (C (algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (D.toBaseLocalization h (D.localizedParameter h))) :
      MvPolynomial (Fin D.numFiberVars) (D.dilatedSubring h)) ∈ nonZeroDivisors _ := by
    apply constant_mem_nonZeroDivisors
    refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · have hy' := congrArg Subtype.val hy
      exact hunit.mul_right_eq_zero.mp hy'
    · have hy' := congrArg Subtype.val hy
      exact hunit.mul_left_eq_zero.mp hy'
  have hx : ∀ x : D.dilatedSubring h, ∃ (n : ℕ) (a : D.BaseLocalization h),
      (algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (D.toBaseLocalization h (D.localizedParameter h))) ^ n * x =
        algebraMap (D.BaseLocalization h) (D.dilatedSubring h) a := by
    intro x
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hs⟩ :=
      IsLocalization.surj (Submonoid.powers (D.toBaseLocalization h (D.localizedParameter h))) x.1
    refine ⟨n, a, ?_⟩
    apply Subtype.ext
    change (algebraMap (D.BaseLocalization h) (Localization.Away (D.toBaseLocalization h (D.localizedParameter h)))
      (D.toBaseLocalization h (D.localizedParameter h))) ^ n * x.1 = _
    rw [mul_comm, ← map_pow]
    exact hs
  have hψC := eq_of_pow_mul_mem_range (algebraMap (D.BaseLocalization h) (D.dilatedSubring h))
    ((D.targetToPolynomial h).comp (D.dilatedToTarget h))
    (C : D.dilatedSubring h →+* MvPolynomial (Fin D.numFiberVars) (D.dilatedSubring h))
    (D.toBaseLocalization h (D.localizedParameter h)) htnz hx
    (RingHom.ext fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, dilatedToTarget_algebraMap]
      exact RingHom.congr_fun hbase a)
  refine MvPolynomial.ringHom_ext (fun x => ?_) (fun j => ?_)
  · simp only [RingHom.comp_apply, RingHom.id_apply, polynomialToTarget, eval₂Hom_C]
    exact RingHom.congr_fun hψC x
  · simp only [RingHom.comp_apply, RingHom.id_apply, polynomialToTarget, eval₂Hom_X', targetToPolynomial_algebraMap,
      ambientToPolynomial, Option.elim, Sum.elim_inr]

lemma polynomialToTarget_bijective (h : MvPolynomial (Fin D.numBaseVars) k) : Function.Bijective (D.polynomialToTarget h) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨D.targetToPolynomial h, fun x => ?_, fun y => ?_⟩
  · exact RingHom.congr_fun (D.targetToPolynomial_comp_polynomialToTarget h) x
  · exact RingHom.congr_fun (D.polynomialToTarget_comp_targetToPolynomial h) y

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
