import Desingularization.FunctorialResolution.GeneralLinearTorsor.ResidueMaps
import Desingularization.FunctorialResolution.GroupoidSmoothness.GenericFreeness.GenericFreeness
universe u

namespace Desingularization.FunctorialResolution.GeneralLinearTorsor

open MvPolynomial

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ} {f : R}

lemma denominator_ne_zero [IsDomain R] (hf : f ≠ 0) : denominator R r f ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (X_ne_zero _) (det_genericMatrix_ne_zero (r := r) R)) ?_
  rwa [Ne, C_eq_zero]

lemma isDomain_frameCoordinateRing [IsDomain R] (hf : f ≠ 0) : IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := by
  exact IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero (r := r) hf))

lemma algebraMap_matrixPolynomialRing_injective [IsDomain R] (hf : f ≠ 0) :
    Function.Injective (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) := by
  exact IsLocalization.injective (M := Submonoid.powers (denominator R r f)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero (r := r) hf))

lemma exists_flat_localization_invariantImageInclusion [Algebra.FiniteType k R] [IsDomain R] (hf : f ≠ 0) {L : ℕ}
    (c₀ : MvPolynomial (Fin L) k →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) :
    ∃ s₀ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f, s₀ ≠ 0 ∧
      ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (Localization.Away s₀)).comp (invariantImageInclusion c₀).toRingHom).Flat := by
  haveI : IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := isDomain_frameCoordinateRing (r := r) hf
  haveI : (RingHom.ker c₀.toRingHom).IsPrime := RingHom.ker_isPrime _
  letI : Algebra (InvariantImage c₀) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := (invariantImageInclusion c₀).toRingHom.toAlgebra
  haveI : IsScalarTower k (InvariantImage c₀) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((invariantImageInclusion c₀).commutes x).symm)
  haveI : Algebra.FiniteType k (MatrixPolynomialRing R r) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  haveI : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := Algebra.FiniteType.trans (S := MatrixPolynomialRing R r) inferInstance inferInstance
  haveI : Algebra.FiniteType (InvariantImage c₀) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have inj : Function.Injective (invariantImageInclusion c₀) := by
    refine (injective_iff_map_eq_zero (invariantImageInclusion c₀)).mpr fun x hx => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hx)
  obtain ⟨g, hg, hflat⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.exists_flat_away
    (R := InvariantImage c₀) (A := _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)
  refine ⟨algebraMap (InvariantImage c₀) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) g, (map_ne_zero_iff _ inj).mpr hg, ?_⟩
  have e : (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (Localization.Away (algebraMap (InvariantImage c₀) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) g))).comp
      (invariantImageInclusion c₀).toRingHom =
      algebraMap (InvariantImage c₀) (Localization.Away (algebraMap (InvariantImage c₀) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) g)) :=
    (IsScalarTower.algebraMap_eq _ _ _).symm
  rw [e, RingHom.flat_algebraMap_iff]
  exact hflat

def localizeFurther (p : R) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p) :=
  liftTriple (pointBase (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)))) (pointMatrix (AlgHom.id k _)) (pointScalar (AlgHom.id k _)) (by
    have h := isUnit_pointScalar_mul_det_mul (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)))
    have e : pointBase (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p))) (f * p) =
        pointBase (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p))) f * pointBase (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p))) p := map_mul _ _ _
    rw [e, ← mul_assoc] at h
    exact isUnit_of_mul_isUnit_left h)

lemma localizeFurther_algebraMap (p : R) (P : MatrixPolynomialRing R r) :
    localizeFurther (k := k) (f := f) p (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) P) = algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) P := by
  rw [localizeFurther, liftTriple_algebraMap]
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; rfl
  | add P₁ P₂ h₁ h₂ => rw [eval₂_add, h₁, h₂, RingHom.map_add]
  | mul_X P₁ i h₁ =>
    rw [eval₂_mul, eval₂_X, h₁, RingHom.map_mul (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p))) P₁ (X i)]
    cases i <;> rfl

lemma pointBase_comp_localizeFurther {D : Type u} [CommRing D] [Algebra k D] (p : R) (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p) →ₐ[k] D) :
    pointBase (y.comp (localizeFurther p)) = pointBase y := by
  rw [pointBase_comp, localizeFurther, pointBase_liftTriple, ← pointBase_comp, AlgHom.comp_id]

lemma pointMatrix_comp_localizeFurther {D : Type u} [CommRing D] [Algebra k D] (p : R) (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p) →ₐ[k] D) :
    pointMatrix (y.comp (localizeFurther p)) = pointMatrix y := by
  rw [pointMatrix_comp, localizeFurther, pointMatrix_liftTriple, ← pointMatrix_comp, AlgHom.comp_id]

lemma pointScalar_comp_localizeFurther {D : Type u} [CommRing D] [Algebra k D] (p : R) (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p) →ₐ[k] D) :
    pointScalar (y.comp (localizeFurther p)) = pointScalar y := by
  rw [pointScalar_comp, localizeFurther, pointScalar_liftTriple, ← pointScalar_comp, AlgHom.comp_id]

lemma pointGL_comp_localizeFurther {D : Type u} [CommRing D] [Algebra k D] (p : R) (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p) →ₐ[k] D) :
    pointGL (y.comp (localizeFurther p)) = pointGL y := by
  apply Units.ext
  rw [coe_pointGL, coe_pointGL]
  exact pointMatrix_comp_localizeFurther p y

lemma localizeFurther_coordinateValue {L N : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (p : R) (i : Fin L) :
    localizeFurther (k := k) (f := f) p (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N i) = _root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue (f * p) κ N i := by
  have h₁ := pointBase_comp_localizeFurther (k := k) (f := f) p (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)))
  have h₂ := pointScalar_comp_localizeFurther (k := k) (f := f) p (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)))
  have h₃ := pointGL_comp_localizeFurther (k := k) (f := f) p (AlgHom.id k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)))
  rw [AlgHom.id_comp] at h₁ h₂ h₃
  rw [invariantCoordinate_eval, h₁, h₂, h₃]
  exact (invariantCoordinate_eval (k := k) κ N (AlgHom.id k _) i).symm

lemma localizeFurther_injective [IsDomain R] (p : R) (hf : f ≠ 0) (hfp : f * p ≠ 0) :
    Function.Injective (localizeFurther (k := k) (r := r) (f := f) p) := by
  refine (injective_iff_map_eq_zero (localizeFurther (k := k) (r := r) (f := f) p)).mpr fun x hx => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (denominator R r f)) x
  have key : localizeFurther (k := k) (f := f) p (IsLocalization.mk' (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) a s) *
      algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) s =
      algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) a := by
    rw [← localizeFurther_algebraMap (k := k) (f := f) p, ← localizeFurther_algebraMap (k := k) (f := f) p, ← map_mul, IsLocalization.mk'_spec]
  rw [hx, zero_mul] at key
  rw [(map_eq_zero_iff _ (algebraMap_matrixPolynomialRing_injective (r := r) hfp)).mp key.symm]
  exact IsLocalization.mk'_zero _

lemma denominator_mul (p : R) : denominator R r (f * p) = denominator R r f * C p := by
  simp only [denominator, C_mul]
  ring

lemma localizeFurther_isLocalization [IsDomain R] (p : R) (hf : f ≠ 0) (hfp : f * p ≠ 0) :
    letI := (localizeFurther (k := k) (r := r) (f := f) p).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (C p)) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) := by
  letI := (localizeFurther (k := k) (r := r) (f := f) p).toRingHom.toAlgebra
  have hlF : ∀ P : MatrixPolynomialRing R r, algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) P) =
      algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) P := fun P => localizeFurther_algebraMap (k := k) (f := f) p P
  have hunit : IsUnit (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (denominator R r f) * algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (C p)) := by
    rw [← map_mul, ← denominator_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine IsLocalization.Away.mk _ ?_ (fun z => ?_) (fun a b h => ⟨0, ?_⟩)
  · rw [hlF]
    exact isUnit_of_mul_isUnit_right hunit
  · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (denominator R r (f * p)) z
    refine ⟨n, IsLocalization.mk' (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) b (⟨denominator R r f ^ n, n, rfl⟩ : Submonoid.powers (denominator R r f)), ?_⟩
    have hs := IsLocalization.mk'_spec (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) b (⟨denominator R r f ^ n, n, rfl⟩ : Submonoid.powers (denominator R r f))
    have e := congrArg (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p))) hs
    rw [map_mul, hlF, hlF] at e
    have hu : IsUnit (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (denominator R r f) ^ n) := (isUnit_of_mul_isUnit_left hunit).pow n
    refine hu.mul_left_inj.mp ?_
    rw [hlF]
    calc z * algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (C p) ^ n * algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (denominator R r f) ^ n
        = z * algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (denominator R r (f * p)) ^ n := by
          have hd : algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (denominator R r (f * p)) =
              algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (denominator R r f) * algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) (C p) := by
            rw [denominator_mul]; exact RingHom.map_mul _ _ _
          rw [hd, mul_pow]; ring
      _ = algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r (f * p)) b := hb
      _ = _ := by rw [← map_pow]; exact e.symm
  · rw [localizeFurther_injective (k := k) p hf hfp h]

lemma twistedResidueMap_algebraMap (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) [q.IsPrime] (P : MatrixPolynomialRing R r) :
    twistedResidueMap (k := k) q (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) P) = algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q)
      (MvPolynomial.map ((Ideal.Quotient.mk q).comp ((algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)).comp C)) P) := by
  rw [twistedResidueMap, liftTriple_algebraMap]
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, map_C]; rfl
  | add P₁ P₂ h₁ h₂ =>
    rw [eval₂_add, h₁, h₂, RingHom.map_add (MvPolynomial.map _), RingHom.map_add (algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q))]
  | mul_X P₁ i h₁ =>
    rw [eval₂_mul, eval₂_X, h₁, RingHom.map_mul (MvPolynomial.map _), map_X,
      RingHom.map_mul (algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q))]
    cases i <;> rfl

end

end Desingularization.FunctorialResolution.GeneralLinearTorsor
