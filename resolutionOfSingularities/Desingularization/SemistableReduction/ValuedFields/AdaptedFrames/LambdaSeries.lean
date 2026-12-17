import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TaylorEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem hasSubst_lift (T : LiftedReductionData p η n n' j m) : HasSubst T.lift :=
  hasSubst_of_constantCoeff_zero fun a => (T.lift_int a).2

noncomputable def scalarFactor (T : LiftedReductionData p η n n' j m) : T.KK →+* GlobalFrames.series m P :=
  ((substAlgHom (R := P) (hasSubst_lift T)).toRingHom).comp T.taylorExpansion

theorem lambdaSeries_apply (T : LiftedReductionData p η n n' j m) (x : T.KK) : scalarFactor T x = subst T.lift (T.taylorExpansion x) := by
  simp [scalarFactor]

theorem constantCoeff_lambdaSeries (T : LiftedReductionData p η n n' j m) (x : T.KK) : constantCoeff (scalarFactor T x) = x := by
  have e : T.taylorExpansion x = (T.taylorExpansion x - C (x : P)) + C (x : P) := by ring
  rw [lambdaSeries_apply, e, subst_add (hasSubst_lift T), subst_C, map_add,
    constantCoeff_subst_eq_zero (hasSubst_lift T) (fun a => (T.lift_int a).2), constantCoeff_C, zero_add]
  rw [map_sub, T.taylorExpansion_coeff, constantCoeff_C, sub_self]

theorem lambdaSeries_coeff_mem_baseField (T : LiftedReductionData p η n n' j m) (c : P) (hc : c ∈ T.K') : scalarFactor T ⟨c, T.le₂ hc⟩ = C c := by
  let Λ' : T.K' →+* GlobalFrames.series m P := (scalarFactor T).comp (Subfield.inclusion T.le₂)
  have := eq_C_of_pullback_eq (p := p) T.u T.opb.1 T.K'.subtype Λ' ?_ ?_ ⟨c, hc⟩
  · exact this
  · intro i
    change scalarFactor T ⟨T.u i, T.le₂ (T.u i).2⟩ = C ((T.u i : T.K') : P)
    have ht : T.taylorExpansion ⟨T.u i, T.le₂ (T.u i).2⟩ = T.st i + C ((T.u i : T.K') : P) := by
      rw [T.st_eq i]; ring
    rw [lambdaSeries_apply, ht, subst_add (hasSubst_lift T), T.lift_st, subst_C, zero_add]
  · intro x; exact constantCoeff_lambdaSeries T _

theorem norm_coeff_lambdaSeries_le (T : LiftedReductionData p η n n' j m) (x : T.KK) (I : Fin m →₀ ℕ) :
    ‖coeff I (scalarFactor T x)‖ ≤ ‖(x : P)‖ := by
  rw [lambdaSeries_apply]
  exact norm_coeff_subst_le (fun a => (T.lift_int a).2) (fun a => (T.lift_int a).1) (norm_nonneg _)
    (T.taylorExpansion_le x) I

theorem mem_subfield (T : LiftedReductionData p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l * η (h l) ∈ T.KK :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (T.le₂ (hA l)) (T.L_le _)

theorem exists_sum_eq (T : LiftedReductionData p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l • T.H.ex ⟨h l, trivial⟩ = scalarFactor T ⟨_, mem_subfield T A hA h⟩ := by
  have e : (⟨_, mem_subfield T A hA h⟩ : T.KK) = ∑ l, (⟨A l, T.le₂ (hA l)⟩ : T.KK) * ⟨η (h l), T.L_le _⟩ := by
    apply Subtype.ext; simp
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, lambdaSeries_coeff_mem_baseField T _ (hA l), lambdaSeries_apply, T.lift_L, smul_eq_C_mul]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
