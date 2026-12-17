import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TaylorCoefficients
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InitialForm
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable (β : Fin j → series j P)

noncomputable def firstMatrix : Matrix (Fin j) (Fin j) (series j P) := Matrix.of fun m l => MvPowerSeries.pderiv (R := P) l (β m)

lemma det_transitionMatrix : (firstMatrix β).det = jacobian β := by
  unfold jacobian firstMatrix
  congr 1
  ext a b
  simp only [Matrix.of_apply, pderiv_eq]

noncomputable def exceptionalCoord (m : Fin j) : MvPowerSeries (Fin j) (series j P) := taylorCoeff (β m) - C (β m)

lemma exceptionalCoord_const (m : Fin j) : constantCoeff (exceptionalCoord β m) = 0 := by
  simp [exceptionalCoord, constantCoeff_taylorCoeff]

lemma exceptionalCoord_linear (m l : Fin j) : coeff (Finsupp.single l 1) (exceptionalCoord β m) = firstMatrix β m l := by
  classical
  rw [exceptionalCoord, map_sub, coeff_single_taylorCoeff, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero),
    sub_zero]
  rfl

noncomputable def secondMatrix : Matrix (Fin j) (Fin j) (series j P) := (jacobian β)⁻¹ • (firstMatrix β).adjugate

variable {β} in
lemma exists_linear_change_of_coordinates (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) : firstMatrix β * secondMatrix β = 1 := by
  rw [secondMatrix, Matrix.mul_smul, Matrix.mul_adjugate, det_transitionMatrix, smul_smul,
    MvPowerSeries.inv_mul_cancel _ hJ.1, one_smul]

noncomputable def generatorCoeff : Fin j → MvPowerSeries (Fin j) (series j P) := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes.gInv (exceptionalCoord β) (firstMatrix β) (secondMatrix β)

variable {β}

lemma coeffFactor_spec (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) :
    (∀ m, constantCoeff (generatorCoeff β m) = 0) ∧ ∀ m, subst (generatorCoeff β) (exceptionalCoord β m) = X m :=
  inverse_spec (exceptionalCoord_const β) (exceptionalCoord_linear β) (exists_linear_change_of_coordinates hJ)

lemma algebraMap_rat (a : P) :
    algebraMap P (MvPowerSeries (Fin j) (series j P)) a = C (C a) := by
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

noncomputable def taylorMap (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P) where
  toFun f := subst (generatorCoeff β) (taylorCoeff f)
  map_one' := by
    rw [map_one, show (1 : MvPowerSeries (Fin j) (series j P)) = C 1 from (map_one C).symm, MvPowerSeries.subst_C]
  map_mul' f g := by rw [map_mul, MvPowerSeries.subst_mul (hasSubst_C (coeffFactor_spec hJ).1)]
  map_zero' := by
    rw [map_zero, show (0 : MvPowerSeries (Fin j) (series j P)) = C 0 from (map_zero C).symm, MvPowerSeries.subst_C]
  map_add' f g := by rw [map_add, subst_add (hasSubst_C (coeffFactor_spec hJ).1)]
  commutes' a := by
    show subst (generatorCoeff β) (taylorCoeff (algebraMap P (series j P) a)) = _
    rw [algebraMap_rat, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      taylorCoeff_C, MvPowerSeries.subst_C]

lemma taylorMap_apply (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (f : series j P) :
    taylorMap hJ f = subst (generatorCoeff β) (taylorCoeff f) := rfl

theorem isTaylorBounded_taylorMap (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) : IsBoundedTaylorSeries β (taylorMap hJ) := by
  refine ⟨fun f => ?_, fun m => ?_⟩
  · rw [taylorMap_apply, constantCoeff_subst (coeffFactor_spec hJ).1, constantCoeff_taylorCoeff]
  · have hs := hasSubst_C (coeffFactor_spec hJ).1
    have e : taylorCoeff (β m) = C (β m) + exceptionalCoord β m := by
      rw [exceptionalCoord]
      ring
    rw [taylorMap_apply, e, subst_add hs, MvPowerSeries.subst_C, (coeffFactor_spec hJ).2 m]

theorem taylor_unique (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (hT : IsBoundedTaylorSeries β T) : T = taylorMap hJ := by
  have hT' := isTaylorBounded_taylorMap hJ
  refine algHom_unique T (taylorMap hJ) finiteTaylorExpansion (fun M x y hx hy => by simpa [add_comm] using initialForm_mul hx hy)
    initialForm_zero initialForm_separable ?_ ?_ β (fun m => by rw [hT.2, hT'.2]) ?_
  · intro l K J h
    have hK : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
    have hJ0 : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
    rw [hK, hJ0, coeff_zero_eq_constantCoeff_apply (T (X l)), hT.1,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
  · intro l
    rw [hT.1, hT'.1]
  · have : (Matrix.of fun m l => constantCoeff (taylorMap hJ (MvPowerSeries.pderiv (R := P) l (β m)))) = firstMatrix β := by
      ext m l
      rw [Matrix.of_apply, hT'.1]
      rfl
    rw [this, det_transitionMatrix]
    exact isUnit_of_norm_constantCoeff hJ

noncomputable abbrev substitution (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (series j P) :=
  (bounded (Fin j) P).toSubring

lemma norm_mixedCoeff_le (J I : Fin j →₀ ℕ) : ‖(jacobianCoeff J I : P)‖ ≤ 1 := by
  rw [jacobianCoeff, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ =>
    IsUltrametricDist.norm_natCast_le_one _ _

lemma mem_coeffsIn_taylorCoeff {f : series j P} (hf : IsBounded f) : CoeffsMem (substitution j P) (taylorCoeff f) := fun I => by
  show IsBounded _
  refine ⟨supNorm f, fun J => ?_⟩
  rw [coeff_taylorCoeff, norm_mul]
  calc ‖(jacobianCoeff J I : P)‖ * ‖coeff (J + I) f‖ ≤ 1 * supNorm f :=
        mul_le_mul (norm_mixedCoeff_le J I) (norm_coeff_le_supNorm hf _) (norm_nonneg _) zero_le_one
    _ = supNorm f := one_mul _

theorem taylorMap_bounded (hb : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) {f : series j P} (hf : IsBounded f)
    (K : Fin j →₀ ℕ) : IsBounded (coeff K (taylorMap hJ f)) := by
  have hA : ∀ m l, firstMatrix β m l ∈ substitution j P := fun m l => by
    show IsBounded _
    rw [firstMatrix, Matrix.of_apply, ← pderiv_eq]
    exact isBounded_pderiv (hb m) l
  have hB : ∀ m l, secondMatrix β m l ∈ substitution j P := by
    intro m l
    let A' : Matrix (Fin j) (Fin j) (substitution j P) := Matrix.of fun m l => ⟨firstMatrix β m l, hA m l⟩
    have hadj : (firstMatrix β).adjugate = (substitution j P).subtype.mapMatrix A'.adjugate := by
      rw [RingHom.map_adjugate]
      rfl
    rw [secondMatrix, Matrix.smul_apply, hadj, smul_eq_mul]
    exact (substitution j P).mul_mem (isBounded_inv hJ) (A'.adjugate m l).2
  have hE : ∀ m, CoeffsMem (substitution j P) (exceptionalCoord β m) := fun m =>
    mem_coeffsIn_sub (mem_coeffsIn_taylorCoeff (hb m)) (mem_coeffsIn_C (hb m))
  have hG : ∀ m, CoeffsMem (substitution j P) (generatorCoeff β m) :=
    mem_coeffsIn_inverse (substitution j P) (exceptionalCoord_const β) (exceptionalCoord_linear β) hE hA hB
  rw [taylorMap_apply]
  exact mem_coeffsIn_subst (coeffFactor_spec hJ).1 hG (mem_coeffsIn_taylorCoeff hf) K

theorem taylor_bounded (hb : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (hT : IsBoundedTaylorSeries β T) {f : series j P} (hf : IsBounded f) (K : Fin j →₀ ℕ) : IsBounded (coeff K (T f)) := by
  rw [taylor_unique hJ T hT]
  exact taylorMap_bounded hb hJ hf K

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
