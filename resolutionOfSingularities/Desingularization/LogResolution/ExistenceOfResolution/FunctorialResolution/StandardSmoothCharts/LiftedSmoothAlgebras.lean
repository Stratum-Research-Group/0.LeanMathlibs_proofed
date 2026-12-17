import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebras
open MvPolynomial

universe u

section

section

variable {R : Type*} [CommRing R] {σ τ : Type*}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.pderiv_inr_rename_inl (t : τ) (q : MvPolynomial σ R) :
    pderiv (Sum.inr t) (rename (Sum.inl : σ → σ ⊕ τ) q) = 0 := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [h, pderiv_X]

end

section

variable {S : Type u} [CommRing S] (I : Ideal S) {B : Type u} [CommRing B] [Algebra (S ⧸ I) B]
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation (S ⧸ I) B ι σ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelation (j : σ) : MvPolynomial ι S :=
  Classical.choose (MvPolynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := I)) (P.relation j))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.map_liftedRelation (j : σ) : MvPolynomial.map (Ideal.Quotient.mk I) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelation I P j) = P.relation j :=
  Classical.choose_spec (MvPolynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := I)) (P.relation j))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian : MvPolynomial ι S :=
  (Matrix.of fun i j : σ => pderiv (P.map i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelation I P j)).det

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.map_liftedJacobian : MvPolynomial.map (Ideal.Quotient.mk I) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P) = P.jacobiMatrix.det := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← pderiv_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.map_liftedRelation,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.aeval_map_liftedJacobian : aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P)) = P.jacobian := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.map_liftedJacobian, Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Algebra.Generators.algebraMap_apply]

variable (u₀ : MvPolynomial ι S)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations : σ ⊕ Unit → MvPolynomial (ι ⊕ Unit) S
  | Sum.inl j => rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelation I P j)
  | Sum.inr _ => X (Sum.inr ()) * rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀) - 1

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra : Type u := MvPolynomial (ι ⊕ Unit) S ⧸ Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))

end

section

variable {S : Type u} [CommRing S] (I : Ideal S) {B : Type u} [CommRing B] [Algebra (S ⧸ I) B]
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation (S ⧸ I) B ι σ) (u₀ : MvPolynomial ι S)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation : Algebra.PreSubmersivePresentation S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀) (ι ⊕ Unit) (σ ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀) (Sum.map P.map id)
    (P.map_inj.sumMap Function.injective_id)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.mk_inverse_mul_liftedJacobian : (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (X (Sum.inr ()))) *
    Ideal.Quotient.mk _ (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀)) = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.det_jacobiMatrix_liftedPreSubmersivePresentation : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation I P u₀).jacobiMatrix.det =
    rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P) * rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀) := by
  set M := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation I P u₀).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun i j => ?_
    simp [M, Matrix.toBlocks₂₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.pderiv_inr_rename_inl]
  have h11 : M.toBlocks₁₁ = (rename (Sum.inl : ι → ι ⊕ Unit) (R := S)).toRingHom.mapMatrix
      (Matrix.of fun i j : σ => pderiv (P.map i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelation I P j)) := by
    refine Matrix.ext fun i j => ?_
    simp [M, Matrix.toBlocks₁₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations, pderiv_rename Sum.inl_injective]
  have h22 : M.toBlocks₂₂ = Matrix.of fun _ _ => (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation I P u₀).Ring) := by
    refine Matrix.ext fun i j => ?_
    simp [M, Matrix.toBlocks₂₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.pderiv_inr_rename_inl, Derivation.leibniz, pderiv_X]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, h11, h22, ← RingHom.map_det]
  rw [Matrix.det_unique (Matrix.of fun (_ : Unit) (_ : Unit) => (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation I P u₀).Ring)),
    Matrix.of_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.isUnit_jacobian_liftedPreSubmersivePresentation : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation I P u₀).jacobian := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.det_jacobiMatrix_liftedPreSubmersivePresentation]
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.mk_inverse_mul_liftedJacobian I P u₀
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P * u₀))) :=
    (Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact h)).isUnit
  have hj : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀))) (rename Sum.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedJacobian I P))) := by
    rw [map_mul, map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  rw [map_mul]
  exact (hj.mul hu)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedSubmersivePresentation : Algebra.SubmersivePresentation S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀) (ι ⊕ Unit) (σ ⊕ Unit) :=
  { _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedPreSubmersivePresentation I P u₀ with jacobian_isUnit := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.isUnit_jacobian_liftedPreSubmersivePresentation I P u₀ }

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.isStandardSmooth_liftedSmoothAlgebra : Algebra.IsStandardSmooth S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedSubmersivePresentation I P u₀).isStandardSmooth

end

section

variable {S : Type u} [CommRing S] (I : Ideal S) {B : Type u} [CommRing B] [Algebra (S ⧸ I) B]
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation (S ⧸ I) B ι σ) (u₀ : MvPolynomial ι S) {u : B} (hu : IsUnit u)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted : MvPolynomial (ι ⊕ Unit) S →+* B :=
  eval₂Hom ((algebraMap (S ⧸ I) B).comp (Ideal.Quotient.mk I))
    (Sum.elim P.val (fun _ => ((P.jacobian_isUnit.mul hu).unit⁻¹ : Bˣ)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_rename (q : MvPolynomial ι S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (rename Sum.inl q) = aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) q) := by
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu).comp (rename (Sum.inl : ι → ι ⊕ Unit) (R := S)).toRingHom =
      (aeval P.val).toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk I)) := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun i => ?_)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, rename_C, map_C, aeval_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted,
        eval₂Hom_C]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted]
  exact congrArg (fun f => f q) this

variable {P u₀}
variable (hu₀ : aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) u₀) = u)
include hu₀

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_liftedRelations (j : σ ⊕ Unit) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀ j) = 0 := by
  rcases j with j | j
  · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_rename, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.map_liftedRelation, Algebra.Presentation.aeval_val_relation]
  · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations, map_sub, map_mul, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_rename, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.aeval_map_liftedJacobian, hu₀]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted, eval₂Hom_X', Sum.elim_inr]
    rw [(P.jacobian_isUnit.mul hu).val_inv_mul, sub_self]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedToTarget : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀ →+* B :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu) (fun a ha => by
    have : Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedRelations I P u₀)) ≤ RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu) :=
      Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted_liftedRelations I hu hu₀ j)
    exact this ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedToTarget_mk (a : MvPolynomial (ι ⊕ Unit) S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedToTarget I hu hu₀ (Ideal.Quotient.mk _ a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu a := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀ ⧸ I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)) →+* B :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedToTarget I hu hu₀) (fun a ha => by
    have : I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)) ≤ RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedToTarget I hu hu₀) := by
      refine Ideal.map_le_iff_le_comap.mpr (fun s hs => ?_)
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu (C s) = 0
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted, Ideal.Quotient.eq_zero_iff_mem.mpr hs]
    exact this ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget_mk_mk (a : MvPolynomial (ι ⊕ Unit) S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.liftedModToTarget I hu hu₀ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ a)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.evalLifted I P hu a := rfl

omit hu₀ in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedBaseToLifted : S ⧸ I →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀ ⧸ I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)))
    (fun s hs => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hs))

omit hu₀ in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted : MvPolynomial ι (S ⧸ I) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀ ⧸ I.map (algebraMap S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebra I P u₀)) :=
  eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedBaseToLifted I) (fun i => Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (X (Sum.inl i))))

omit hu₀ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted_map (q : MvPolynomial ι S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted I (P := P) (u₀ := u₀) (MvPolynomial.map (Ideal.Quotient.mk I) q) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (rename Sum.inl q)) := by
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted I (P := P) (u₀ := u₀)).comp (MvPolynomial.map (Ideal.Quotient.mk I)) =
      (Ideal.Quotient.mk _).comp ((Ideal.Quotient.mk _).comp (rename (Sum.inl : ι → ι ⊕ Unit) (R := S)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun i => ?_)
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedBaseToLifted]
      rfl
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.reducedPolyToLifted]
  exact congrArg (fun f => f q) this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.LiftedSmoothAlgebras
