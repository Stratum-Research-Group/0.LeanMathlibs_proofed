import Desingularization.SemistableReduction.LevelSubgroups.PowerSeriesOrderBounds
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TangentSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity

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

noncomputable def baseProjection (hj : j ≤ n) : Fin n → MvPowerSeries (Fin n) P :=
  fun l => subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) (baseVars (P := P) hj l)

lemma constantCoeff_baseProjection (hj : j ≤ n) (l : Fin n) : constantCoeff (baseProjection (P := P) hj l) = 0 := by
  unfold baseProjection
  exact constantCoeff_subst_eq_zero (hasSubst_X_castLE (P := P) hj)
    (fun m => constantCoeff_X (R := P) _) (constantCoeff_baseVars hj l)

lemma hasSubst_baseProjection (hj : j ≤ n) : HasSubst (baseProjection (P := P) hj) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_baseProjection hj)

lemma subst_baseProjection (hj : j ≤ n) (g : MvPowerSeries (Fin n) P) :
    subst (baseProjection hj) g = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (subst (baseVars (P := P) hj) g) := by
  rw [subst_comp_subst_apply (hasSubst_baseVars (P := P) hj) (hasSubst_X_castLE (P := P) hj)]
  rfl

lemma baseProjection_castLE (hj : j ≤ n) (m : Fin j) :
    baseProjection (P := P) hj (Fin.castLE hj m) = X (Fin.castLE hj m) := by
  have : baseVars (P := P) hj (Fin.castLE hj m) = X m := by
    unfold baseVars
    rw [dif_pos (by simp)]
    rfl
  rw [baseProjection, this, subst_X (hasSubst_X_castLE (P := P) hj)]

lemma subst_baseProjection_subst_X_castLE (hj : j ≤ n) (f : MvPowerSeries (Fin j) P) :
    subst (baseProjection hj) (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f) =
      subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f := by
  rw [subst_comp_subst_apply (hasSubst_X_castLE (P := P) hj) (hasSubst_baseProjection (P := P) hj)]
  congr 1
  funext m
  rw [subst_X (hasSubst_baseProjection (P := P) hj), baseProjection_castLE]

theorem apply_castLE_eq_subst_baseVars_of_subst_eq (hj : j ≤ n) (β β' : Fin j → MvPowerSeries (Fin j) P)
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
  set B : Fin j → MvPowerSeries (Fin n) P := fun m => subst (baseProjection hj) (A m) with hB
  have hB0 : ∀ m, constantCoeff (B m) = 0 := fun m =>
    constantCoeff_subst_eq_zero (hasSubst_baseProjection (P := P) hj) (constantCoeff_baseProjection hj) (hA0 m)
  have hBA : ∀ i, subst B (β i) = subst A (β i) := fun i => by
    rw [hB, ← subst_comp_subst_apply hsA (hasSubst_baseProjection (P := P) hj), ← hcomp, h, subst_baseProjection_subst_X_castLE]
  have := eq_of_subst_eq_of_det_ne_zero β hdet hB0 hA0 hBA
  have hi := congrFun this i
  rw [← subst_baseProjection]
  exact hi.symm

end

end Desingularization.SemistableReduction.AnalyticFrames.TangentSubstitution
