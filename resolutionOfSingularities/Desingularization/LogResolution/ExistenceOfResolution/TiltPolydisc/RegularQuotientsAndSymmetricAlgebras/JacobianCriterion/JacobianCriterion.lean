import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Unramified.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.JacobianCriterion
section
open MvPolynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.etale_of_jacobian_unit {R Q T : Type*} [CommRing R] [CommRing Q] [CommRing T]
    [Algebra R Q] [Algebra Q T] (_ : Algebra R T)
    (hRQT : algebraMap R T = (algebraMap Q T).comp (algebraMap R Q)) (k : ℕ)
    (v : Fin k → MvPolynomial (Fin k) R)
    (e : (MvPolynomial (Fin k) R ⧸ Ideal.span (Set.range v)) ≃ₐ[R] Q)
    (d : Q) [IsLocalization.Away d T]
    (hd : d = e (Ideal.Quotient.mk _ (Matrix.of fun i j => pderiv j (v i)).det)) :
    Algebra.Etale R T := by
  classical
  have : IsScalarTower R Q T := IsScalarTower.of_algebraMap_eq' hRQT
  let P1 : Algebra.PreSubmersivePresentation R Q (Fin k) (Fin k) :=
    (Algebra.PreSubmersivePresentation.naive (v := v) id Function.injective_id).ofAlgEquiv e
  let P2 : Algebra.PreSubmersivePresentation Q T Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway T d
  have hj1 : P1.jacobian = d := by
    rw [hd, Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv]
    congr 1
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hM : (Algebra.PreSubmersivePresentation.naive (v := v) id Function.injective_id).jacobiMatrix =
        (Matrix.of fun i j => pderiv j (v i)).transpose := by
      ext i j
      simp [Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
    rw [hM, Matrix.det_transpose]
    rfl
  have hunit : IsUnit (P2.comp P1).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, hj1, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit d).mul (IsLocalization.Away.algebraMap_isUnit d)
  let P : Algebra.SubmersivePresentation R T (Unit ⊕ Fin k) (Unit ⊕ Fin k) :=
    { toPreSubmersivePresentation := P2.comp P1, jacobian_isUnit := hunit }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R T :=
    P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

end

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv (R₀ : Type*) [CommRing R₀] (m k : ℕ) :
    MvPolynomial (Fin m ⊕ Fin k) R₀ ≃ₐ[R₀] MvPolynomial (Fin k) (MvPolynomial (Fin m) R₀) :=
  (renameEquiv R₀ (Equiv.sumComm (Fin m) (Fin k))).trans (sumAlgEquiv R₀ (Fin k) (Fin m))

variable {R₀ : Type*} [CommRing R₀] {m k : ℕ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv_X_inl (i : Fin m) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k (X (Sum.inl i)) = C (X i) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv, sumAlgEquiv_X_inr]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv_C (a : R₀) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k (C a) = C (C a) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv, sumAlgEquiv_C_inl]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv_rename_inl (x : MvPolynomial (Fin m) R₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k (rename (Sum.inl : Fin m → Fin m ⊕ Fin k) x) = C x := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv_X_inl]

end

section

variable {R₀ : Type*} [CommRing R₀] {m k : ℕ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.span_eq_map_sumPolynomialEquiv (g : Fin k → MvPolynomial (Fin m ⊕ Fin k) R₀) :
    Ideal.span (Set.range g) = (Ideal.span (Set.range fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k (g i))).map
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k).symm.toRingEquiv := by
  rw [Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun i => ?_))
  simp

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientEquiv (g : Fin k → MvPolynomial (Fin m ⊕ Fin k) R₀) :
    (MvPolynomial (Fin k) (MvPolynomial (Fin m) R₀) ⧸ Ideal.span (Set.range fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k (g i))) ≃+*
      (MvPolynomial (Fin m ⊕ Fin k) R₀ ⧸ Ideal.span (Set.range g)) :=
  Ideal.quotientEquiv _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k).symm.toRingEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.span_eq_map_sumPolynomialEquiv g)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientEquiv_mk (g : Fin k → MvPolynomial (Fin m ⊕ Fin k) R₀) (x : MvPolynomial (Fin k) (MvPolynomial (Fin m) R₀)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientEquiv g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k).symm x) := rfl

@[instance_reducible]
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientAlgebra (g : Fin k → MvPolynomial (Fin m ⊕ Fin k) R₀) :
    Algebra (MvPolynomial (Fin m) R₀) (MvPolynomial (Fin m ⊕ Fin k) R₀ ⧸ Ideal.span (Set.range g)) :=
  ((Ideal.Quotient.mk _).comp (rename (R := R₀) (Sum.inl : Fin m → Fin m ⊕ Fin k)).toRingHom).toAlgebra

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientAlgEquiv (g : Fin k → MvPolynomial (Fin m ⊕ Fin k) R₀) :
    letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientAlgebra g
    (MvPolynomial (Fin k) (MvPolynomial (Fin m) R₀) ⧸ Ideal.span (Set.range fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k (g i))) ≃ₐ[MvPolynomial (Fin m) R₀]
      (MvPolynomial (Fin m ⊕ Fin k) R₀ ⧸ Ideal.span (Set.range g)) :=
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientAlgebra g
  AlgEquiv.ofRingEquiv (f := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientEquiv g) (fun x => by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientEquiv g (Ideal.Quotient.mk _ (C x)) = Ideal.Quotient.mk _ (rename Sum.inl x)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientEquiv_mk]
    congr 1
    rw [AlgEquiv.symm_apply_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv_rename_inl])

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientAlgEquiv_mk (g : Fin k → MvPolynomial (Fin m ⊕ Fin k) R₀) (x : MvPolynomial (Fin k) (MvPolynomial (Fin m) R₀)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.quotientAlgEquiv g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.sumPolynomialEquiv R₀ m k).symm x) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.JacobianCriterion
