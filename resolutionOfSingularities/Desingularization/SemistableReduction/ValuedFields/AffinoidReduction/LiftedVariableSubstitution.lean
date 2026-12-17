import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AutomorphismLift
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RingHomSection
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {Q : Type u} [NormedField Q]

lemma hasSubst_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h : ∀ i, constantCoeff (a i) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero h

lemma constantCoeff_subst_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h : ∀ i, constantCoeff (a i) = 0)
    {f : MvPowerSeries σ Q} (hf : constantCoeff f = 0) : constantCoeff (subst a f) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_zero h) h hf

lemma map_subst_zero {σ τ : Type} [Finite σ] {Q' : Type u} [NormedField Q'] (φ : Q →+* Q')
    {a : σ → MvPowerSeries τ Q} (h : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ Q) :
    map φ (subst a f) = subst (fun i => map φ (a i)) (map φ f) := map_subst (hasSubst_zero h) f

lemma constantCoeff_map {σ : Type} {Q' : Type u} [NormedField Q'] (φ : Q →+* Q') {f : MvPowerSeries σ Q}
    (hf : constantCoeff f = 0) : constantCoeff (map φ f) = 0 := by
  rw [MvPowerSeries.constantCoeff_map, hf, map_zero]

lemma map_liftVars {n j : ℕ} (hj : j ≤ n) {Q' : Type u} [NormedField Q'] (φ : Q →+* Q') (f : series j Q) :
    map φ (chartLift hj f) = chartLift hj (map φ f) := by
  unfold chartLift
  rw [map_subst_zero φ (fun m => constantCoeff_X _)]
  congr 1
  funext m
  exact map_X _ _

lemma subst_liftVars {n j : ℕ} (hj : j ≤ n) {Y : Type} (ci : Fin n → MvPowerSeries Y Q)
    (hci : ∀ m, constantCoeff (ci m) = 0) (f : series j Q) :
    subst ci (chartLift hj f) = subst (fun m => ci (Fin.castLE hj m)) f := by
  unfold chartLift
  rw [subst_comp_subst_apply (hasSubst_zero fun m => constantCoeff_X _) (hasSubst_zero hci)]
  congr 1
  funext m
  exact subst_X (hasSubst_zero hci) _

theorem smul_stable {n j : ℕ} (hj : j ≤ n) {Y : Type} (τ : Y → MvPowerSeries Y Q) [Finite Y]
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (cg ci : Fin n → MvPowerSeries Y Q)
    (hcg : ∀ m, constantCoeff (cg m) = 0) (hci : ∀ m, constantCoeff (ci m) = 0)
    (wg wi σ σ0 : Fin j → series j Q) (hwi : ∀ m, constantCoeff (wi m) = 0)
    (hσ0c : ∀ m, constantCoeff (σ0 m) = 0)
    (τ0 : Fin n → series n Q) (hτσ : ∀ m, τ0 (Fin.castLE hj m) = chartLift hj (σ0 m))
    (hAB : ∀ m, subst τ (cg m) = subst ci (τ0 m))
    (hσ : ∀ i, subst wi (σ i) = subst σ0 (wg i)) (i : Fin j) :
    subst τ (subst cg (chartLift hj (wg i))) = subst (fun i' => subst ci (chartLift hj (wi i'))) (σ i) := by
  have hcg' : ∀ m, constantCoeff (cg (Fin.castLE hj m)) = 0 := fun m => hcg _
  have hci' : ∀ m, constantCoeff (ci (Fin.castLE hj m)) = 0 := fun m => hci _
  rw [subst_liftVars hj cg hcg, subst_comp_subst_apply (hasSubst_zero hcg') (hasSubst_zero hτ0)]
  have hR : (fun i' => subst ci (chartLift hj (wi i'))) =
      fun i' => subst (fun m => ci (Fin.castLE hj m)) (wi i') :=
    funext fun i' => subst_liftVars hj ci hci _
  rw [hR, ← subst_comp_subst_apply (hasSubst_zero hwi) (hasSubst_zero hci'), hσ i,
    subst_comp_subst_apply (hasSubst_zero hσ0c) (hasSubst_zero hci')]
  congr 1
  funext m
  rw [← subst_liftVars hj ci hci (σ0 m), ← hτσ m, hAB]

lemma subst_sumElim_inl {n : ℕ} (τ' : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q)
    (hτ' : ∀ m, constantCoeff (τ' m) = 0) (F : series n Q) :
    subst (Sum.elim τ' fun z => z.elim0) (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) F) =
      subst τ' F := by
  have h0 : ∀ x, constantCoeff ((Sum.elim τ' fun z : Fin 0 => z.elim0) x) = 0 := by
    intro x
    rcases x with m | z
    · exact hτ' m
    · exact z.elim0
  rw [subst_comp_subst_apply (hasSubst_zero fun m => constantCoeff_X _) (hasSubst_zero h0)]
  congr 1
  funext m
  rw [subst_X (hasSubst_zero h0)]
  rfl

lemma map_subst_inl {n : ℕ} {Q' : Type u} [NormedField Q'] (φ : Q →+* Q') (F : series n Q) :
    map φ (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) F) =
      subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q')) (map φ F) := by
  rw [map_subst_zero φ (fun m => constantCoeff_X _)]
  congr 1
  funext m
  exact map_X _ _

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
