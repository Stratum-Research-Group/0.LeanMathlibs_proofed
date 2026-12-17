import Desingularization.LogResolution.AdditivePolynomials.RingEquivNearIdentity
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem hasSubst_liftSeries (T : SettingWithHull p η n n' j m) : HasSubst T.lift :=
  hasSubst_of_constantCoeff_zero fun a => (T.lift_int a).2

noncomputable def substLiftTaylor (T : SettingWithHull p η n n' j m) : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P :=
  ((MvPowerSeries.substAlgHom (R := P) (hasSubst_liftSeries T)).toRingHom).comp T.taylor

theorem substLiftTaylor_apply (T : SettingWithHull p η n n' j m) (x : T.KK) : substLiftTaylor T x = subst T.lift (T.taylor x) := by
  simp [substLiftTaylor]

theorem constantCoeff_substLiftTaylor (T : SettingWithHull p η n n' j m) (x : T.KK) : constantCoeff (substLiftTaylor T x) = x := by
  have e : T.taylor x = (T.taylor x - C (x : P)) + C (x : P) := by ring
  rw [substLiftTaylor_apply, e, subst_add (hasSubst_liftSeries T), subst_C, map_add,
    constantCoeff_subst_eq_zero (hasSubst_liftSeries T) (fun a => (T.lift_int a).2), constantCoeff_C, zero_add]
  rw [map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

theorem substLiftTaylor_of_mem_coeffField (T : SettingWithHull p η n n' j m) (c : P) (hc : c ∈ T.K') : substLiftTaylor T ⟨c, T.le₂ hc⟩ = C c := by
  let Λ' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := (substLiftTaylor T).comp (Subfield.inclusion T.le₂)
  have := eq_C_of_pBasis (p := p) T.u T.opb.1 T.K'.subtype Λ' ?_ ?_ ⟨c, hc⟩
  · exact this
  · intro i
    change substLiftTaylor T ⟨T.u i, T.le₂ (T.u i).2⟩ = C ((T.u i : T.K') : P)
    have ht : T.taylor ⟨T.u i, T.le₂ (T.u i).2⟩ = T.st i + C ((T.u i : T.K') : P) := by
      rw [T.st_eq i]; ring
    rw [substLiftTaylor_apply, ht, subst_add (hasSubst_liftSeries T), T.lift_st, subst_C, zero_add]
  · intro x; exact constantCoeff_substLiftTaylor T _

theorem norm_coeff_substLiftTaylor_le (T : SettingWithHull p η n n' j m) (x : T.KK) (I : Fin m →₀ ℕ) :
    ‖coeff I (substLiftTaylor T x)‖ ≤ ‖(x : P)‖ := by
  rw [substLiftTaylor_apply]
  exact norm_coeff_subst_le (fun a => (T.lift_int a).2) (fun a => (T.lift_int a).1) (norm_nonneg _)
    (T.norm_coeff_taylor_le x) I

theorem sum_mul_mem_ambientField (T : SettingWithHull p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l * η (h l) ∈ T.KK :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (T.le₂ (hA l)) (T.L_le _)

theorem sum_smul_expansion_eq_substLiftTaylor (T : SettingWithHull p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l • T.H.ex ⟨h l, trivial⟩ = substLiftTaylor T ⟨_, sum_mul_mem_ambientField T A hA h⟩ := by
  have e : (⟨_, sum_mul_mem_ambientField T A hA h⟩ : T.KK) = ∑ l, (⟨A l, T.le₂ (hA l)⟩ : T.KK) * ⟨η (h l), T.L_le _⟩ := by
    apply Subtype.ext; simp
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, substLiftTaylor_of_mem_coeffField T _ (hA l), substLiftTaylor_apply, T.lift_L, smul_eq_C_mul]

end

end Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
