import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LineFlowSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type} [Finite σ] {R : Type*} [CommRing R]

noncomputable def lineThroughOrigin (σ : Type) (R : Type*) [CommRing R] : Option σ → PowerSeries R :=
  fun o => Option.elim o PowerSeries.X fun _ => 0

lemma constantCoeff_lineThroughOrigin (o : Option σ) : constantCoeff (lineThroughOrigin σ R o) = 0 := by
  cases o with
  | none => exact constantCoeff_X _
  | some x => simp [lineThroughOrigin]

lemma hasSubst_lineThroughOrigin : HasSubst (lineThroughOrigin σ R) := hasSubst_of_constantCoeff_zero constantCoeff_lineThroughOrigin

lemma coeff_subst_lineThroughOrigin (f : MvPowerSeries (Option σ) R) (n : ℕ) :
    PowerSeries.coeff n (subst (lineThroughOrigin σ R) f) = coeff (Finsupp.single none n) f := by
  classical
  change coeff (Finsupp.single () n) (subst (lineThroughOrigin σ R) f) = _
  rw [coeff_subst hasSubst_lineThroughOrigin, finsum_eq_single _ (Finsupp.single none n)]
  · rw [Finsupp.prod_single_index (h := fun s e => lineThroughOrigin σ R s ^ e) (pow_zero _)]
    change _ • PowerSeries.coeff n ((PowerSeries.X : PowerSeries R) ^ n) = _
    rw [PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one]
  · intro d hd
    by_cases h : ∃ x, d (some x) ≠ 0
    · obtain ⟨x, hx⟩ := h
      have : (d.prod fun s e => lineThroughOrigin σ R s ^ e) = 0 :=
        Finset.prod_eq_zero (i := some x) (Finsupp.mem_support_iff.2 hx)
          (by simp [lineThroughOrigin, zero_pow hx])
      rw [this, map_zero, smul_zero]
    · push Not at h
      have hd' : d = Finsupp.single none (d none) := by
        ext o; cases o with
        | none => simp
        | some x => simp [h x]
      rw [hd', Finsupp.prod_single_index (h := fun s e => lineThroughOrigin σ R s ^ e) (pow_zero _)]
      change _ • PowerSeries.coeff n ((PowerSeries.X : PowerSeries R) ^ d none) = 0
      rw [PowerSeries.coeff_X_pow, if_neg, smul_zero]
      intro e; apply hd; rw [hd', e]

theorem subst_lineThroughOrigin_of_isLineFlow [DecidableEq σ] {P : Type u} [NormedField P] (β : σ → MvPowerSeries σ P) (i : σ)
    (lam : P) (φ : σ → MvPowerSeries (Option σ) P) (hφ : IsLineFlow β i lam φ) (m : σ) :
    (subst (fun s => subst (lineThroughOrigin σ P) (φ s)) (β m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  have hA := hasSubst_lineThroughOrigin (σ := σ) (R := P)
  have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero fun s => (hφ.1 s).2
  have hX : HasSubst (fun s : σ => (X (some s) : MvPowerSeries (Option σ) P)) :=
    hasSubst_of_constantCoeff_zero fun s => constantCoeff_X _
  have e := congrArg (subst (lineThroughOrigin σ P)) (hφ.2.2 m)
  rw [subst_comp_subst_apply hφs hA, ← coe_substAlgHom hA, map_add, coe_substAlgHom,
    subst_comp_subst_apply hX hA] at e
  rw [e]
  have e0 : (fun s : σ => subst (lineThroughOrigin σ P) (X (some s) : MvPowerSeries (Option σ) P)) = 0 := by
    funext s; rw [subst_X hA]; rfl
  rw [e0, subst_zero_eq_C_constantCoeff, Algebra.algebraMap_self, MvPowerSeries.map_id]
  congr 1
  split_ifs
  · rw [← coe_substAlgHom hA, map_mul, coe_substAlgHom, subst_C, subst_X hA]; rfl
  · rw [← coe_substAlgHom hA, map_zero]
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.LineFlowSubstitution
