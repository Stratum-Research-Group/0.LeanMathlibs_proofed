import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.SmoothDimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRings
open AlgebraicGeometry CategoryTheory

universe u

section

variable (p : ℕ) [Fact p.Prime]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial : Type u := Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation : Unit → MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) := fun _ => MvPolynomial.X 0 * MvPolynomial.X 1 - 1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing : Type u := MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) ⧸ Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation.{u} p))

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.instCommRingTorusCoordinateRing : CommRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p) := Ideal.Quotient.commRing _

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.instAlgebraTorusCoordinateRing : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p) := Ideal.Quotient.algebra _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk : MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p := Ideal.Quotient.mk _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.isUnit_mk_X_zero : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation.{u} p))) (MvPolynomial.X 0)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation.{u} p))) (MvPolynomial.X 0) *
      Ideal.Quotient.mk _ (MvPolynomial.X 1) = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨(), rfl⟩
  have h2 : Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation.{u} p))) (MvPolynomial.X 1) *
      Ideal.Quotient.mk _ (MvPolynomial.X 0) = 1 := by
    rw [← map_mul, mul_comm (MvPolynomial.X 1 : MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p)), map_mul]; exact h
  exact ⟨⟨_, _, h, h2⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusCoordinateRing_standardSmooth : Algebra.IsStandardSmoothOfRelativeDimension 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p) := by
  let P0 := Algebra.PreSubmersivePresentation.naive (v := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation.{u} p) (fun _ : Unit => (1 : Fin 2))
    (fun _ _ _ => rfl)
  have hj : IsUnit P0.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique]
    have hd : P0.jacobiMatrix default default = MvPolynomial.X 0 := by
      rw [show P0.jacobiMatrix default default = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation.{u} p ()).pderiv 1 from
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ _ _]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation, MvPolynomial.pderiv_X]
    rw [hd]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.isUnit_mk_X_zero p
  let P : Algebra.SubmersivePresentation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p) (Fin 2) Unit := ⟨P0, hj⟩
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom (r0 : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p :=
  Polynomial.eval₂RingHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0 ^ r0 * MvPolynomial.X 1))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing (r0 : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom p r0) ![_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)])
    (by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom p r0)
        ![_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)]))).mpr ?_ ha
      rintro _ ⟨_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusRelation, map_sub, map_mul, MvPolynomial.eval₂Hom_X', map_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← map_mul, ← map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p), ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_mk (r0 : ℕ) (g : MvPolynomial (Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p g) =
      MvPolynomial.eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom p r0) ![_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)] g :=
  Ideal.Quotient.lift_mk _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_comp_algebraMap (r0 : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom p r0 := by
  refine RingHom.ext fun a => ?_
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.C a)) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_mk, MvPolynomial.eval₂Hom_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorMk_X_one_mul_X_two : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2) = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p), ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_X_zero (r0 : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.X 0)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 1) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_mk, MvPolynomial.eval₂Hom_X']; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_X_one (r0 : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.X 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 2) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_mk, MvPolynomial.eval₂Hom_X']; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_C_X_mul_X_one (r0 : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.C Polynomial.X * MvPolynomial.X 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 0) ^ r0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_mk, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [map_mul, map_pow, mul_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootTorsorMk_X_one_mul_X_two, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_finite (r0 : ℕ) (hr : 1 ≤ r0) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing.{u} p r0).Finite := by
  refine RingHom.IsIntegral.to_finite ?_ ?_
  · have hX : ∀ i : Fin 3, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0).IsIntegralElem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X i)) := by
      intro i
      fin_cases i
      · refine ⟨Polynomial.X ^ r0 - Polynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.C Polynomial.X * MvPolynomial.X 1)),
          Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_C_X_mul_X_one]
        exact sub_self _
      · have := RingHom.isIntegralElem_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0) (x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.X 0))
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_X_zero] at this; exact this
      · have := RingHom.isIntegralElem_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0) (x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.X 1))
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_X_one] at this; exact this
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction g using MvPolynomial.induction_on with
    | C a =>
      have : (Ideal.Quotient.mk _ (MvPolynomial.C a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p) =
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusMk p (MvPolynomial.C (Polynomial.C a))) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_mk, MvPolynomial.eval₂Hom_C]
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      rw [this]; exact RingHom.isIntegralElem_map _
    | add g h hg hh => rw [map_add]; exact RingHom.IsIntegralElem.add _ hg hh
    | mul_X g i hg => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hg (hX i)
  · refine RingHom.FiniteType.of_comp_finiteType (f := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p)).comp Polynomial.C) ?_
    have he : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing p r0).comp ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.LocalIntPolynomial.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRing.{u} p)).comp Polynomial.C) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p) := by
      rw [← RingHom.comp_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.torusToRootTorsorRing_comp_algebraMap]
      refine RingHom.ext fun a => ?_
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.rootPowerRingHom]
    rw [he]
    exact RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Ideal.span {(MvPolynomial.X 1 * MvPolynomial.X 2 - 1 :
        MvPolynomial (Fin 3) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))})) (Ideal.Quotient.mkₐ_surjective _ _))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.TorusCoordinateRings
