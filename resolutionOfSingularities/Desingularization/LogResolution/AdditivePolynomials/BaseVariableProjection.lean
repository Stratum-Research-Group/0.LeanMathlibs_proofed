import Desingularization.LogResolution.AdditivePolynomials.PowerSeriesOrder
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

section
variable {P : Type u} [Field P] {n j : ℕ}

noncomputable def baseVars (hj : j ≤ n) : Fin n → MvPowerSeries (Fin j) P :=
  fun l => if h : (l : ℕ) < j then X ⟨l, h⟩ else 0

lemma constantCoeff_baseVars (hj : j ≤ n) (l : Fin n) : constantCoeff (baseVars (P := P) hj l) = 0 := by
  unfold baseVars
  split_ifs <;> simp

lemma hasSubst_baseVars (hj : j ≤ n) : HasSubst (baseVars (P := P) hj) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_baseVars hj)

lemma hasSubst_X_castLE (hj : j ≤ n) :
    HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X (R := P) _)

noncomputable def projBase (hj : j ≤ n) : Fin n → MvPowerSeries (Fin n) P :=
  fun l => subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (baseVars (P := P) hj l)

lemma constantCoeff_projBase (hj : j ≤ n) (l : Fin n) : constantCoeff (projBase (P := P) hj l) = 0 := by
  unfold projBase
  exact constantCoeff_subst_eq_zero (hasSubst_X_castLE (P := P) hj)
    (fun m => constantCoeff_X (R := P) _) (constantCoeff_baseVars hj l)

lemma hasSubst_projBase (hj : j ≤ n) : HasSubst (projBase (P := P) hj) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_projBase hj)

lemma subst_projBase (hj : j ≤ n) (g : MvPowerSeries (Fin n) P) :
    subst (projBase hj) g = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (subst (baseVars (P := P) hj) g) := by
  rw [subst_comp_subst_apply (hasSubst_baseVars (P := P) hj) (hasSubst_X_castLE (P := P) hj)]
  rfl

lemma projBase_castLE (hj : j ≤ n) (m : Fin j) :
    projBase (P := P) hj (Fin.castLE hj m) = X (Fin.castLE hj m) := by
  have : baseVars (P := P) hj (Fin.castLE hj m) = X m := by
    unfold baseVars
    rw [dif_pos (by simp)]
    rfl
  rw [projBase, this, subst_X (hasSubst_X_castLE (P := P) hj)]

lemma subst_projBase_subst_X_castLE (hj : j ≤ n) (f : MvPowerSeries (Fin j) P) :
    subst (projBase hj) (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f) =
      subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f := by
  rw [subst_comp_subst_apply (hasSubst_X_castLE (P := P) hj) (hasSubst_projBase (P := P) hj)]
  congr 1
  funext m
  rw [subst_X (hasSubst_projBase (P := P) hj), projBase_castLE]

theorem eq_subst_baseVars_of_subst_eq (hj : j ≤ n) (β β' : Fin j → MvPowerSeries (Fin j) P)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0)
    (τ : Fin n → MvPowerSeries (Fin n) P) (h0 : ∀ m, constantCoeff (τ m) = 0)
    (h : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β i)) =
      subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β' i)) (i : Fin j) :
    τ (Fin.castLE hj i) = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (subst (baseVars (P := P) hj) (τ (Fin.castLE hj i))) := by
  have hτ : HasSubst τ := hasSubst_of_constantCoeff_zero h0
  set A : Fin j → MvPowerSeries (Fin n) P := fun m => τ (Fin.castLE hj m) with hA
  have hA0 : ∀ m, constantCoeff (A m) = 0 := fun m => h0 _
  have hsA : HasSubst A := hasSubst_of_constantCoeff_zero hA0
  have hcomp : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (β i)) =
      subst A (β i) := fun i => by
    rw [subst_comp_subst_apply (hasSubst_X_castLE (P := P) hj) hτ]
    congr 1
    funext m
    rw [subst_X hτ]
  set B : Fin j → MvPowerSeries (Fin n) P := fun m => subst (projBase hj) (A m) with hB
  have hB0 : ∀ m, constantCoeff (B m) = 0 := fun m =>
    constantCoeff_subst_eq_zero (hasSubst_projBase (P := P) hj) (constantCoeff_projBase hj) (hA0 m)
  have hBA : ∀ i, subst B (β i) = subst A (β i) := fun i => by
    rw [hB, ← subst_comp_subst_apply hsA (hasSubst_projBase (P := P) hj), ← hcomp, h, subst_projBase_subst_X_castLE]
  have := eq_of_subst_eq_of_det_ne_zero β hdet hB0 hA0 hBA
  have hi := congrFun this i
  rw [← subst_projBase]
  exact hi.symm

end

end Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion
