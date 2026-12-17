import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
import Desingularization.Ultralimits.CoeffVanishingIdeal
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

noncomputable def liftedTaylor (Z : Y.OriginHull) (x : L.KK) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := subst Z.lift (Y.taylor x)

theorem hasSubst_lift (Z : Y.OriginHull) : HasSubst Z.lift :=
  hasSubst_of_constantCoeff_zero fun a => (Z.lift_int a).2

theorem liftedTaylor_pointEmbedding (Z : Y.OriginHull) (h : K) : liftedTaylor Z ⟨L.η h, Y.L_le h⟩ = Z.H.ex ⟨h, trivial⟩ :=
  Z.lift_L h

theorem constantCoeff_shiftedTowerSeries (i : Fin j) : constantCoeff (Y.st' i) = 0 := by
  rw [Y.st_eq, map_sub, Y.constantCoeff_taylor, constantCoeff_C, sub_self]

theorem liftedTaylor_baseField (Z : Y.OriginHull) (x : L.K') : liftedTaylor Z ⟨x, L.le₂ x.2⟩ = C (x : E.Q) := by
  unfold liftedTaylor
  rw [Y.tay'_eq, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_shiftedTowerSeries) (hasSubst_lift Z)]
  have h0 : (fun i => subst Z.lift (Y.st' i)) = (0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) := funext Z.lift_st
  rw [h0, subst_zero_eq_C_constantCoeff, Y.tay'_c, map_C]; rfl

theorem norm_coeff_liftedTaylor_le (Z : Y.OriginHull) (x : L.KK) (J : Fin (n - j) →₀ ℕ) :
    ‖coeff J (liftedTaylor Z x)‖ ≤ ‖(x : E.Q)‖ := by
  classical
  unfold liftedTaylor
  refine Desingularization.Ultralimits.CoefficientVanishing.norm_coeff_subst_le zero_le_one (fun a => (Z.lift_int a).2)
    (fun a J' => (Z.lift_int a).1 J') (norm_nonneg _) (fun d => ?_) J
  rw [one_pow, mul_one]; exact Y.norm_coeff_taylor_le x d

end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
