import Desingularization.ReductionOrder.CurriedTaylor
import Desingularization.ReductionOrder.IteratedOrderIdeal
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.CoordinateLineTaylorExpansion
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

noncomputable def jacobianMatrix : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Matrix.of fun m l => MvPowerSeries.pderiv (R := P) l (β m)

lemma det_jacobianMatrix : (jacobianMatrix β).det = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian jacobianMatrix
  congr 1; ext a b; simp only [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]

noncomputable def taylorIncrement (m : Fin j) : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried (β m) - C (β m)

lemma constantCoeff_taylorIncrement (m : Fin j) : constantCoeff (taylorIncrement β m) = 0 := by
  simp [taylorIncrement, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_taylorCurried]

lemma coeff_single_one_taylorIncrement (m l : Fin j) : coeff (Finsupp.single l 1) (taylorIncrement β m) = jacobianMatrix β m l := by
  classical
  rw [taylorIncrement, map_sub, Desingularization.NilpotentDerivations.OrderIdeals.coeff_single_taylorCurried, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero]
  rfl

noncomputable def jacobianRightInverse : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)⁻¹ • (jacobianMatrix β).adjugate

variable {β} in
lemma jacobianMatrix_mul_jacobianRightInverse (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : jacobianMatrix β * jacobianRightInverse β = 1 := by
  rw [jacobianRightInverse, Matrix.mul_smul, Matrix.mul_adjugate, det_jacobianMatrix, smul_smul,
    MvPowerSeries.inv_mul_cancel _ hJ.1, one_smul]

noncomputable def taylorInverseCoords : Fin j → MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.compInverse (taylorIncrement β) (jacobianMatrix β) (jacobianRightInverse β)

variable {β}

lemma taylorInverseCoords_constantCoeff_and_subst_taylorIncrement (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) :
    (∀ m, constantCoeff (taylorInverseCoords β m) = 0) ∧ ∀ m, subst (taylorInverseCoords β) (taylorIncrement β m) = X m :=
  Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_compInverse_eq_zero_and_subst_eq_X (constantCoeff_taylorIncrement β) (coeff_single_one_taylorIncrement β) (jacobianMatrix_mul_jacobianRightInverse hJ)

lemma algebraMap_eq_C_C (a : P) :
    algebraMap P (MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a = C (C a) := by
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

noncomputable def taylorMap (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  toFun f := subst (taylorInverseCoords β) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried f)
  map_one' := by
    rw [map_one, show (1 : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = C 1 from (map_one C).symm, MvPowerSeries.subst_C]
  map_mul' f g := by rw [map_mul, subst_mul (Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (taylorInverseCoords_constantCoeff_and_subst_taylorIncrement hJ).1)]
  map_zero' := by
    rw [map_zero, show (0 : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = C 0 from (map_zero C).symm, MvPowerSeries.subst_C]
  map_add' f g := by rw [map_add, subst_add (Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (taylorInverseCoords_constantCoeff_and_subst_taylorIncrement hJ).1)]
  commutes' a := by
    show subst (taylorInverseCoords β) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) a)) = _
    rw [algebraMap_eq_C_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried_C, MvPowerSeries.subst_C]

lemma taylorMap_apply (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    taylorMap hJ f = subst (taylorInverseCoords β) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried f) := rfl

theorem isTaylorExpansionInCoords_taylorMap (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : IsTaylorExpansionInCoords β (taylorMap hJ) := by
  refine ⟨fun f => ?_, fun m => ?_⟩
  · rw [taylorMap_apply, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_subst_of_constantCoeff_eq_zero (taylorInverseCoords_constantCoeff_and_subst_taylorIncrement hJ).1, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_taylorCurried]
  · have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (taylorInverseCoords_constantCoeff_and_subst_taylorIncrement hJ).1
    have e : Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried (β m) = C (β m) + taylorIncrement β m := by rw [taylorIncrement]; ring
    rw [taylorMap_apply, e, subst_add hs, MvPowerSeries.subst_C, (taylorInverseCoords_constantCoeff_and_subst_taylorIncrement hJ).2 m]

theorem eq_taylorMap_of_isTaylorExpansionInCoords (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : IsTaylorExpansionInCoords β T) : T = taylorMap hJ := by
  have hT' := isTaylorExpansionInCoords_taylorMap hJ
  refine Desingularization.NilpotentDerivations.OrderIdeals.algHom_eq_of_isUnit_jacobian T (taylorMap hJ) Desingularization.NilpotentDerivations.OrderIdeals.iteratedOrderIdeal (fun M x y hx hy => by simpa [add_comm] using Desingularization.NilpotentDerivations.OrderIdeals.mul_mem_iteratedOrderIdeal_add hx hy)
    Desingularization.NilpotentDerivations.OrderIdeals.mem_iteratedOrderIdeal_zero Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_of_approx_iteratedOrderIdeal ?_ ?_ β (fun m => by rw [hT.2, hT'.2]) ?_
  · intro l K J h
    have hK : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
    have hJ0 : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
    rw [hK, hJ0, coeff_zero_eq_constantCoeff_apply (T (X l)), hT.1, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X]
  · intro l; rw [hT.1, hT'.1]
  · have : (Matrix.of fun m l => constantCoeff (taylorMap hJ (MvPowerSeries.pderiv (R := P) l (β m)))) = jacobianMatrix β := by
      ext m l; rw [Matrix.of_apply, hT'.1]; rfl
    rw [this, det_jacobianMatrix]; exact Desingularization.NilpotentDerivations.OrderIdeals.isUnit_of_hasConstantNorm hJ

noncomputable abbrev boundedSubring (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).toSubring

lemma norm_taylorCoeff_le_one (J I : Fin j →₀ ℕ) : ‖(Desingularization.NilpotentDerivations.OrderIdeals.prodChoose J I : P)‖ ≤ 1 := by
  rw [Desingularization.NilpotentDerivations.OrderIdeals.prodChoose, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => IsUltrametricDist.norm_natCast_le_one _ _

lemma coeffIn_boundedSubring_taylorCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NilpotentDerivations.OrderIdeals.CoeffsMem (boundedSubring j P) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried f) := fun I => by
  show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs _
  refine ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun J => ?_⟩
  rw [Desingularization.NilpotentDerivations.OrderIdeals.coeff_coeff_taylorCurried, norm_mul]
  calc ‖(Desingularization.NilpotentDerivations.OrderIdeals.prodChoose J I : P)‖ * ‖coeff (J + I) f‖ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm f :=
        mul_le_mul (norm_taylorCoeff_le_one J I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _) (norm_nonneg _) zero_le_one
    _ = Desingularization.NonarchimedeanAnalysis.supNorm f := one_mul _

theorem isBounded_coeff_taylorMap (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (K : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorMap hJ f)) := by
  have hA : ∀ m l, jacobianMatrix β m l ∈ boundedSubring j P := fun m l => by
    show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs _
    rw [jacobianMatrix, Matrix.of_apply, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) l
  have hB : ∀ m l, jacobianRightInverse β m l ∈ boundedSubring j P := by
    intro m l
    let A' : Matrix (Fin j) (Fin j) (boundedSubring j P) := Matrix.of fun m l => ⟨jacobianMatrix β m l, hA m l⟩
    have hadj : (jacobianMatrix β).adjugate = (boundedSubring j P).subtype.mapMatrix A'.adjugate := by
      rw [RingHom.map_adjugate]; rfl
    rw [jacobianRightInverse, Matrix.smul_apply, hadj, smul_eq_mul]
    exact (boundedSubring j P).mul_mem (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_inv hJ) (A'.adjugate m l).2
  have hE : ∀ m, Desingularization.NilpotentDerivations.OrderIdeals.CoeffsMem (boundedSubring j P) (taylorIncrement β m) := fun m =>
    Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_sub (coeffIn_boundedSubring_taylorCoeffs (hb m)) (Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_C (hb m))
  have hG : ∀ m, Desingularization.NilpotentDerivations.OrderIdeals.CoeffsMem (boundedSubring j P) (taylorInverseCoords β m) :=
    Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_compInverse (boundedSubring j P) (constantCoeff_taylorIncrement β) (coeff_single_one_taylorIncrement β) hE hA hB
  rw [taylorMap_apply]
  exact Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_subst (taylorInverseCoords_constantCoeff_and_subst_taylorIncrement hJ).1 hG (coeffIn_boundedSubring_taylorCoeffs hf) K

theorem isBounded_coeff_of_isTaylorExpansionInCoords (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : IsTaylorExpansionInCoords β T) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := by
  rw [eq_taylorMap_of_isTaylorExpansionInCoords hJ T hT]; exact isBounded_coeff_taylorMap hb hJ hf K

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.CoordinateLineTaylorExpansion
