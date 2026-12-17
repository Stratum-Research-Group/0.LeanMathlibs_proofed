import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
import Desingularization.Ultralimits.CoeffVanishingIdeal
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

noncomputable def substTaylor (Z : Y.FullHull) (x : L.KK) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := subst Z.lift (Y.taylor x)

theorem hasSubst_originLift (Z : Y.FullHull) : HasSubst Z.lift :=
  hasSubst_of_constantCoeff_zero fun a => (Z.lift_int a).2

theorem substTaylor_point (Z : Y.FullHull) (h : K) : substTaylor Z ⟨L.η h, Y.L_le h⟩ = Z.H.ex ⟨h, trivial⟩ :=
  Z.lift_L h

theorem constantCoeff_shiftedTowerCoord (i : Fin j) : constantCoeff (Y.st' i) = 0 := by
  rw [Y.st_eq, map_sub, Y.constantCoeff_taylor, constantCoeff_C, sub_self]

theorem substTaylor_baseField (Z : Y.FullHull) (x : L.K') : substTaylor Z ⟨x, L.le₂ x.2⟩ = C (x : E.Q) := by
  unfold substTaylor
  rw [Y.tay'_eq, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_shiftedTowerCoord) (hasSubst_originLift Z)]
  have h0 : (fun i => subst Z.lift (Y.st' i)) = (0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) := funext Z.lift_st
  rw [h0, subst_zero_eq_C_constantCoeff, Y.tay'_c, map_C]; rfl

theorem norm_coeff_substTaylor_le (Z : Y.FullHull) (x : L.KK) (J : Fin (n - j) →₀ ℕ) :
    ‖coeff J (substTaylor Z x)‖ ≤ ‖(x : E.Q)‖ := by
  classical
  unfold substTaylor
  refine Desingularization.Ultralimits.CoefficientVanishing.norm_coeff_subst_le zero_le_one (fun a => (Z.lift_int a).2)
    (fun a J' => (Z.lift_int a).1 J') (norm_nonneg _) (fun d => ?_) J
  rw [one_pow, mul_one]; exact Y.norm_coeff_taylor_le x d

end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
