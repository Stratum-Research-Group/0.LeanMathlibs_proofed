import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.AffineQuasiProjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

attribute [local instance] MvPolynomial.gradedAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_comp_of_isImmersion {X Y : Scheme.{u}} {R : Type u} [CommRing R] (g : X ⟶ Y) [IsImmersion g]
    (f : Y ⟶ Spec (CommRingCat.of R)) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver (g ≫ f) := by
  obtain ⟨N, j, hj, hjf⟩ := h
  exact ⟨N, g ≫ j, inferInstance, by rw [Category.assoc, hjf]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_X_mem_homogeneousSubmodule_one (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X R i)

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval (b : Fin n → B) : MvPolynomial (Fin (n + 1)) R →+* B :=
  (MvPolynomial.aeval (Fin.cons 1 b : Fin (n + 1) → B)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval_X_zero (b : Fin n → B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval (R := R) b (MvPolynomial.X 0) = 1 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom (b : Fin n → B) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X 0) →+* B :=
  (Localization.awayLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval (R := R) b) (MvPolynomial.X 0)
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval_X_zero]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (MvPolynomial.X (R := R) (0 : Fin (n + 1)))))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_mk (b : Fin n → B) (m : ℕ) (x : MvPolynomial (Fin (n + 1)) R) (hx) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom b (HomogeneousLocalization.Away.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_X_mem_homogeneousSubmodule_one R n 0) m x hx) = _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval b x := by
  have := Localization.awayLift_mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval (R := R) b) (MvPolynomial.X 0) x 1
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval_X_zero, one_mul]) m
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_C_mem_homogeneousSubmodule_zero (r : R) : (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) R) ∈
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (0 • 1) := by
  rw [zero_smul]
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ r)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_C (b : Fin n → B) (r : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom b (HomogeneousLocalization.fromZeroRingHom _ _
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) r)) =
      algebraMap R B r := by
  have h : HomogeneousLocalization.fromZeroRingHom _ _
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) r) =
      HomogeneousLocalization.Away.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_X_mem_homogeneousSubmodule_one R n 0) 0 (MvPolynomial.C r)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_C_mem_homogeneousSubmodule_zero r) := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk, pow_zero]
    exact congrArg₂ Localization.mk (SetLike.GradeZero.coe_algebraMap _ r) rfl
  rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_mk]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_surjective (f : MvPolynomial (Fin n) R →ₐ[R] B) (hf : Function.Surjective f) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom (R := R) (fun i => f (MvPolynomial.X i))) := by
  intro y
  obtain ⟨P, rfl⟩ := hf y
  have hfe : f = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  suffices f P ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom (R := R) (fun i => f (MvPolynomial.X i))).range from this
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨_, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_C, MvPolynomial.algHom_C]⟩
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ⟨HomogeneousLocalization.Away.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_X_mem_homogeneousSubmodule_one R n 0) 1 (MvPolynomial.X i.succ)
      (by rw [smul_eq_mul, one_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_X_mem_homogeneousSubmodule_one R n _), ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_mk]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.dehomogenizedEval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.spec_map_awayXZeroRingHom_eq (b : Fin n → B) :
    Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom (R := R) b)) ≫ Proj.awayι _ (MvPolynomial.X 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_X_mem_homogeneousSubmodule_one R n 0) Nat.one_pos ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R n =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext r
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_C b r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_spec_of_finiteType [Algebra.FiniteType R B] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹_›
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom (R := R) (fun i => f (MvPolynomial.X i))))) :=
    IsClosedImmersion.spec_of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom_surjective f hf)
  exact ⟨n, Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.awayXZeroRingHom (R := R) (fun i => f (MvPolynomial.X i)))) ≫
    Proj.awayι _ (MvPolynomial.X 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.mvPolynomial_X_mem_homogeneousSubmodule_one R n 0) Nat.one_pos, inferInstance,
    by rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.spec_map_awayXZeroRingHom_eq]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_of_isAffine {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver f := by
  let φ : CommRingCat.of R ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso _).inv ≫ f.appTop
  have hφ : φ.hom.FiniteType := by
    have h1 : f.appTop.hom.FiniteType :=
      HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f ‹_›
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)
  let _ : Algebra R Γ(Y, ⊤) := φ.hom.toAlgebra
  have : Algebra.FiniteType R Γ(Y, ⊤) := hφ
  have key : Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, ⊤))) = f := by
    change Y.isoSpec.hom ≫ Spec.map φ = f
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  rw [← key]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_comp_of_isImmersion _ _ _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_spec_of_finiteType

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.AffineQuasiProjective
