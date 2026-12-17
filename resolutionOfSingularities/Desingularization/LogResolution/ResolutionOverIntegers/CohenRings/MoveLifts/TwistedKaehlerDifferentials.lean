import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.HomogeneousDecomposition
universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedFormallyUnramifiedAfterInverting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations TensorProduct

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {A : Subalgebra k K}
variable (R : Type v) [CommRing R] [Algebra R A]

abbrev LaurentTensorKaehler (R : Type v) [CommRing R] (A : Subalgebra k K) [Algebra R A] (j : ℕ) :=
  AddMonoidAlgebra A (Fin j → ℤ) ⊗[A] KaehlerDifferential R A

noncomputable def coeffwiseDifferential (A : Subalgebra k K) [Algebra R A] (j : ℕ) : AddMonoidAlgebra A (Fin j → ℤ) →+ LaurentTensorKaehler R A j :=
  (Finsupp.liftAddHom fun n => (TensorProduct.mk A (AddMonoidAlgebra A (Fin j → ℤ)) (KaehlerDifferential R A)
      (AddMonoidAlgebra.single n 1)).toAddMonoidHom.comp
      ((KaehlerDifferential.D R A : A →ₗ[R] KaehlerDifferential R A).toAddMonoidHom)).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := A) (M := Fin j → ℤ)).toAddMonoidHom

lemma coeffwiseDifferential_single (n : Fin j → ℤ) (a : A) :
    coeffwiseDifferential R A j (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n 1 ⊗ₜ KaehlerDifferential.D R A a := by
  simp [coeffwiseDifferential, AddMonoidAlgebra.coeffAddEquiv]

lemma single_one_tmul_smul (m : Fin j → ℤ) (a : A) (x : KaehlerDifferential R A) :
    AddMonoidAlgebra.single m (1 : A) ⊗ₜ[A] (a • x) = AddMonoidAlgebra.single m a ⊗ₜ[A] x := by
  rw [← TensorProduct.smul_tmul (R := A), AddMonoidAlgebra.smul_single', mul_one]

lemma single_smul_tmul (m m' : Fin j → ℤ) (a : A) (x : KaehlerDifferential R A) :
    AddMonoidAlgebra.single m a • (AddMonoidAlgebra.single m' (1 : A) ⊗ₜ[A] x) =
      AddMonoidAlgebra.single (m + m') a ⊗ₜ[A] x := by
  rw [TensorProduct.smul_tmul']
  congr 1
  change AddMonoidAlgebra.single m a * AddMonoidAlgebra.single m' (1 : A) = _
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

lemma coeffwiseDifferential_mul (c c' : AddMonoidAlgebra A (Fin j → ℤ)) :
    coeffwiseDifferential R A j (c * c') = c • coeffwiseDifferential R A j c' + c' • coeffwiseDifferential R A j c := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_smul, map_add, smul_add]; abel
  | single l a =>
    induction c' using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add, add_smul]; abel
    | single l' b =>
      rw [AddMonoidAlgebra.single_mul_single, coeffwiseDifferential_single, coeffwiseDifferential_single, coeffwiseDifferential_single, Derivation.leibniz, tmul_add,
        single_one_tmul_smul, single_one_tmul_smul, single_smul_tmul, single_smul_tmul, add_comm l' l]

noncomputable def coeffLinearMap (A : Subalgebra k K) [Algebra R A] (m : Fin j → ℤ) : LaurentTensorKaehler R A j →ₗ[A] KaehlerDifferential R A :=
  TensorProduct.lift (LinearMap.mk₂ A (fun (b : AddMonoidAlgebra A (Fin j → ℤ)) (x : KaehlerDifferential R A) =>
      b.coeff m • x)
    (fun b b' x => by simp [add_smul]) (fun a b x => by simp [mul_smul])
    (fun b x x' => by simp) (fun a b x => by simp [smul_comm a (b.coeff m) x]))

lemma coeffLinearMap_tmul (m : Fin j → ℤ) (b : AddMonoidAlgebra A (Fin j → ℤ)) (x : KaehlerDifferential R A) :
    coeffLinearMap R A m (b ⊗ₜ x) = b.coeff m • x := by
  simp [coeffLinearMap]

variable (G : TorusGrading k K j) (hI : G.IsGradedSubalgebra A)

def TwistedLaurentKaehler (G : TorusGrading k K j) (hI : G.IsGradedSubalgebra A) (R : Type v) [CommRing R] [Algebra R A] : Type _ := LaurentTensorKaehler R A j

noncomputable instance instAddCommGroupTwistedLaurentKaehler : AddCommGroup (TwistedLaurentKaehler G hI R) :=
  inferInstanceAs (AddCommGroup (LaurentTensorKaehler R A j))
noncomputable instance instModuleAddMonoidAlgebraTwistedLaurentKaehler :
    Module (AddMonoidAlgebra A (Fin j → ℤ)) (TwistedLaurentKaehler G hI R) :=
  inferInstanceAs (Module _ (LaurentTensorKaehler R A j))
noncomputable instance instA : Module A (TwistedLaurentKaehler G hI R) := Module.compHom _ (coaction G hI)
noncomputable instance instR : Module R (TwistedLaurentKaehler G hI R) := Module.compHom _ (algebraMap R A)
instance instIsScalarTowerTwistedLaurentKaehler : IsScalarTower R A (TwistedLaurentKaehler G hI R) := ⟨fun r a x => by
  change (coaction G hI (r • a)) • x = coaction G hI (algebraMap R A r) • (coaction G hI a • x)
  rw [Algebra.smul_def, map_mul, mul_smul]⟩

variable {R} in
noncomputable def twistedDerivation (hR : ∀ r : R, coeffwiseDifferential R A j (coaction G hI (algebraMap R A r)) = 0) : Derivation R A (TwistedLaurentKaehler G hI R) :=
  Derivation.mk'
    { toFun := fun a => (coeffwiseDifferential R A j (coaction G hI a) : LaurentTensorKaehler R A j)
      map_add' := fun a b => by simp only [map_add]; rfl
      map_smul' := fun r a => by
        change coeffwiseDifferential R A j (coaction G hI (r • a)) = coaction G hI (algebraMap R A r) • coeffwiseDifferential R A j (coaction G hI a)
        rw [Algebra.smul_def, map_mul, coeffwiseDifferential_mul, hR, smul_zero, add_zero] }
    (fun a b => by
      change coeffwiseDifferential R A j (coaction G hI (a * b)) = coaction G hI a • coeffwiseDifferential R A j (coaction G hI b) + coaction G hI b • coeffwiseDifferential R A j (coaction G hI a)
      rw [map_mul, coeffwiseDifferential_mul])

lemma evalOne_eq_sum (c : AddMonoidAlgebra A (Fin j → ℤ)) : evalOne A j c = c.coeff.sum (fun _ b => b) := by
  rw [evalOne, AddMonoidAlgebra.lift_apply]
  simp

theorem coaction_coeff_zero_mem_annihilator (hR : ∀ r : R, coeffwiseDifferential R A j (coaction G hI (algebraMap R A r)) = 0) {y : A}
    (hy : y ∈ Module.annihilator A (KaehlerDifferential R A)) :
    (coaction G hI y).coeff 0 ∈ Module.annihilator A (KaehlerDifferential R A) := by
  have hom : ∀ (m : Fin j → ℤ) (a : A), (a : K) ∈ G.pc m →
      (coaction G hI y).coeff 0 • KaehlerDifferential.D R A a = 0 := by
    intro m a ha
    have h1 : (twistedDerivation G hI hR).liftKaehlerDifferential (y • KaehlerDifferential.D R A a) = 0 := by
      rw [Module.mem_annihilator.mp hy, map_zero]
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D] at h1
    change (coaction G hI y) • coeffwiseDifferential R A j (coaction G hI a) = (0 : LaurentTensorKaehler R A j) at h1
    rw [coaction_apply G hI a, degreeDecomposition_of_mem_component G hI ha, coeffwiseDifferential_single, smul_tmul', smul_eq_mul] at h1
    have h2 := congrArg (coeffLinearMap R A m) h1
    rw [coeffLinearMap_tmul, map_zero, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul 0 (by simp), mul_one] at h2
    exact h2
  rw [Module.mem_annihilator]
  intro ω
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [← evalOne_degreeDecomposition G hI a, evalOne_eq_sum, Finsupp.sum, map_sum, Finset.smul_sum]
    exact Finset.sum_eq_zero fun n _ => hom n _ (isHomogeneousDecomposition_degreeDecomposition G hI a n)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_comm, hx, smul_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedFormallyUnramifiedAfterInverting
