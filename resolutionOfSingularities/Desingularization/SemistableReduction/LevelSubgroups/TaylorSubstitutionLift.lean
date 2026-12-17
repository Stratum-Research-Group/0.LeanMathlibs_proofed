import Desingularization.SemistableReduction.LevelSubgroups.RingEquivNearIdentity
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem hasSubst_originLift (T : HullSetting p η n n' j m) : HasSubst T.lift :=
  hasSubst_of_constantCoeff_zero fun a => (T.lift_int a).2

noncomputable def taylorSubstLift (T : HullSetting p η n n' j m) : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P :=
  ((MvPowerSeries.substAlgHom (R := P) (hasSubst_originLift T)).toRingHom).comp T.taylor

theorem taylorSubstLift_apply (T : HullSetting p η n n' j m) (x : T.KK) : taylorSubstLift T x = subst T.lift (T.taylor x) := by
  simp [taylorSubstLift]

theorem constantCoeff_taylorSubstLift (T : HullSetting p η n n' j m) (x : T.KK) : constantCoeff (taylorSubstLift T x) = x := by
  have e : T.taylor x = (T.taylor x - C (x : P)) + C (x : P) := by ring
  rw [taylorSubstLift_apply, e, subst_add (hasSubst_originLift T), subst_C, map_add,
    constantCoeff_subst_eq_zero (hasSubst_originLift T) (fun a => (T.lift_int a).2), constantCoeff_C, zero_add]
  rw [map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

theorem taylorSubstLift_coeffField_eq_C (T : HullSetting p η n n' j m) (c : P) (hc : c ∈ T.K') : taylorSubstLift T ⟨c, T.le₂ hc⟩ = C c := by
  let Λ' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := (taylorSubstLift T).comp (Subfield.inclusion T.le₂)
  have := eq_C_of_pBasis (p := p) T.u T.opb.1 T.K'.subtype Λ' ?_ ?_ ⟨c, hc⟩
  · exact this
  · intro i
    change taylorSubstLift T ⟨T.u i, T.le₂ (T.u i).2⟩ = C ((T.u i : T.K') : P)
    have ht : T.taylor ⟨T.u i, T.le₂ (T.u i).2⟩ = T.st i + C ((T.u i : T.K') : P) := by
      rw [T.st_eq i]; ring
    rw [taylorSubstLift_apply, ht, subst_add (hasSubst_originLift T), T.lift_st, subst_C, zero_add]
  · intro x; exact constantCoeff_taylorSubstLift T _

theorem norm_coeff_taylorSubstLift_le (T : HullSetting p η n n' j m) (x : T.KK) (I : Fin m →₀ ℕ) :
    ‖coeff I (taylorSubstLift T x)‖ ≤ ‖(x : P)‖ := by
  rw [taylorSubstLift_apply]
  exact norm_coeff_subst_le (fun a => (T.lift_int a).2) (fun a => (T.lift_int a).1) (norm_nonneg _)
    (T.norm_coeff_taylor_le x) I

theorem sum_mul_mem_ambientField (T : HullSetting p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l * η (h l) ∈ T.KK :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (T.le₂ (hA l)) (T.L_le _)

theorem sum_smul_expansion_eq_taylorSubstLift (T : HullSetting p η n n' j m) {r : ℕ} (A : Fin r → P) (hA : ∀ l, A l ∈ T.K') (h : Fin r → K) :
    ∑ l, A l • T.H.ex ⟨h l, trivial⟩ = taylorSubstLift T ⟨_, sum_mul_mem_ambientField T A hA h⟩ := by
  have e : (⟨_, sum_mul_mem_ambientField T A hA h⟩ : T.KK) = ∑ l, (⟨A l, T.le₂ (hA l)⟩ : T.KK) * ⟨η (h l), T.L_le _⟩ := by
    apply Subtype.ext; simp
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, taylorSubstLift_coeffField_eq_C T _ (hA l), taylorSubstLift_apply, T.lift_L, smul_eq_C_mul]

end

end Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
