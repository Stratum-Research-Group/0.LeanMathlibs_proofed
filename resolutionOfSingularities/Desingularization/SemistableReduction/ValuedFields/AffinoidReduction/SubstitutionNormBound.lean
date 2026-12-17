import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ThetaIntermediateField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdmissibleAutomorphism
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PartialDerivative
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

theorem norm_subst_le_of_bounded {σ τ : Type} [Finite σ] [DecidableEq τ] {a : σ → MvPowerSeries τ E}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s J, ‖coeff J (a s)‖ ≤ 1)
    {F : MvPowerSeries σ E} (hF : IsBounded F) : IsBounded (subst a F) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst a F) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  have hcoef : ∀ J, ‖coeff J (subst a F)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
    intro J
    refine Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor.norm_coeff_subst_le zero_le_one ha0 ha (SeriesComposition.supNorm_nonneg F)
      (fun d => ?_) J
    rw [one_pow, mul_one]
    exact SeriesComposition.norm_coeff_le_supNorm hF d
  exact ⟨⟨_, hcoef⟩, SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg F) hcoef⟩

theorem supNorm_subst_algEquiv [CompleteSpace E] {m : ℕ} {c : Fin m → series m E} (hc : IsAutomorphism c) (h0 : ∀ l, constantCoeff (c l) = 0)
    {F : series m E} (hF : IsBounded F) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst c F) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  classical
  have hint : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c l) := fun l => (hc.1 l).1
  obtain ⟨hb, hle⟩ := norm_subst_le_of_bounded h0 (fun s J => hint s J) hF
  refine le_antisymm hle ?_
  have hlin : ∀ a' b, coeff (Finsupp.single b 1) (c a') = constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (c a')) := by
    intro a' b
    rw [← coeff_zero_eq_constantCoeff_apply, SeriesComposition.coeff_pderiv, zero_add]
    simp
  have hdet : ‖(Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')).det‖ = 1 := by
    have hmat : (Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')) =
        (Matrix.of fun a' b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (c a')).map constantCoeff := by
      ext a' b
      rw [Matrix.of_apply, hlin]
      rfl
    rw [hmat, show ((Matrix.of fun a' b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (c a')).map constantCoeff).det =
      constantCoeff (Matrix.of fun a' b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (c a')).det from (RingHom.map_det _ _).symm]
    exact hc.2
  obtain ⟨G, hGA, -, hGc⟩ := SeriesComposition.inv_zero hint h0 hdet
  have hG0 : ∀ l, constantCoeff (G l) = 0 := fun l => norm_le_zero_iff.1 (hGA l).2
  have hFe : subst G (subst c F) = F := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0)
      (hasSubst_of_constantCoeff_zero hG0)]
    have hfun : (fun l => subst G (c l)) = fun l => (X l : series m E) := funext fun l => by
      rw [← SeriesComposition.comp_eq_subst hG0]
      exact hGc l
    rw [hfun]
    exact congrFun subst_self F
  have hfin := (norm_subst_le_of_bounded hG0 (fun s J => (hGA s).1 J) hb).2
  rwa [hFe] at hfin
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
