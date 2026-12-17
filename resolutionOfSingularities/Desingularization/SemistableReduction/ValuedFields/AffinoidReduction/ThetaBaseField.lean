import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Hulls
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HigherDerivation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

noncomputable def theta (Z : Y.BaseHull) (x : L.KK) : series (n - j) E.Q := subst Z.lift (Y.expansion x)

theorem hasSubst_lift (Z : Y.BaseHull) : HasSubst Z.lift :=
  hasSubst_of_constantCoeff_zero fun a => (Z.lift_int a).2

theorem theta_eta (Z : Y.BaseHull) (h : K) : theta Z ⟨L.η h, Y.L_le h⟩ = Z.H.ex ⟨h, trivial⟩ :=
  Z.lift_L h

theorem map_const (i : Fin j) : constantCoeff (Y.st' i) = 0 := by
  rw [Y.st_eq, map_sub, Y.expansion_coeff, constantCoeff_C, sub_self]

theorem theta_mem_baseField (Z : Y.BaseHull) (x : L.K') : theta Z ⟨x, L.le₂ x.2⟩ = C (x : E.Q) := by
  unfold theta
  rw [Y.tay'_eq, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero map_const) (hasSubst_lift Z)]
  have h0 : (fun i => subst Z.lift (Y.st' i)) = (0 : Fin j → series (n - j) E.Q) := funext Z.lift_st
  rw [h0, subst_zero_eq_C_constantCoeff, Y.tay'_c, map_C]; rfl

theorem norm_coeff_theta_le (Z : Y.BaseHull) (x : L.KK) (J : Fin (n - j) →₀ ℕ) :
    ‖coeff J (theta Z x)‖ ≤ ‖(x : E.Q)‖ := by
  classical
  unfold theta
  refine Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor.norm_coeff_subst_le zero_le_one (fun a => (Z.lift_int a).2)
    (fun a J' => (Z.lift_int a).1 J') (norm_nonneg _) (fun d => ?_) J
  rw [one_pow, mul_one]; exact Y.expansion_le x d

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
