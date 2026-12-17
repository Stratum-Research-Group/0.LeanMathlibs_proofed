import Desingularization.SemistableReduction.PthRootSeries.PthPowerNormalForm
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]

lemma coeffsNormLeOne_map_of_isometry (iP : P →+* Q) (hiso : ∀ x, ‖iP x‖ = ‖x‖) {σ : Type} {f : MvPowerSeries σ P}
    (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (map iP f) := fun I => by rw [coeff_map, hiso]; exact hf I

lemma constantCoeff_map_eq_zero (iP : P →+* Q) {σ : Type} {f : MvPowerSeries σ P}
    (hf : constantCoeff f = 0) : constantCoeff (map iP f) = 0 := by
  rw [constantCoeff_map, hf, map_zero]

theorem exists_subst_eq_of_pow_eq_subst_map {n p : ℕ} [Fact p.Prime] [CharP P p] [CharP Q p] (iP : P →+* Q)
    (hiso : ∀ x, ‖iP x‖ = ‖x‖)
    (i : Fin n) {c0 d : Fin n → MvPowerSeries (Fin n) P}
    (hd : ∀ m, CoeffsNormLeOne (d m) ∧ constantCoeff (d m) = 0) (hdc : ∀ m, subst d (c0 m) = X m)
    (hc0 : ∀ m, constantCoeff (c0 m) = 0)
    {F G1 : MvPowerSeries (Fin n) P} {κ r : P} (hr : r ^ p = κ) (hκ : κ ≠ 0)
    (hF : subst c0 F = κ • X i + G1 ^ p)
    {σ' : Type} [Fintype σ'] (τ0 : Fin n → MvPowerSeries σ' Q)
    (hτ0 : ∀ m, CoeffsNormLeOne (τ0 m) ∧ constantCoeff (τ0 m) = 0)
    (W : MvPowerSeries σ' Q) (hW : W ^ p = subst τ0 (map iP F)) :
    ∃ τ : Fin n → MvPowerSeries σ' Q, (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      (∀ l, subst τ (map iP (subst (substPowVar p i) (c0 l))) = τ0 l) ∧
      subst τ (map iP (r • X i + subst (substPowVar p i) G1)) = W := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP (MvPowerSeries σ' Q) p :=
    charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ' Q)).injective p
  have hds : HasSubst d := hasSubst_of_constantCoeff_eq_zero (fun m => (hd m).2)
  have hcs : HasSubst c0 := hasSubst_of_constantCoeff_eq_zero hc0
  have hτ0s : HasSubst τ0 := hasSubst_of_constantCoeff_zero (fun m => (hτ0 m).2)
  set τ' : Fin n → MvPowerSeries σ' Q := fun l => subst τ0 (map iP (d l)) with hτ'def
  have hτ' : ∀ m, CoeffsNormLeOne (τ' m) ∧ constantCoeff (τ' m) = 0 := fun m =>
    ⟨coeffsNormLeOne_subst (fun s => (hτ0 s).2) (fun s => (hτ0 s).1) (coeffsNormLeOne_map_of_isometry iP hiso (hd m).1),
     constantCoeff_subst_eq_zero hτ0s (fun s => (hτ0 s).2) (constantCoeff_map_eq_zero iP (hd m).2)⟩
  have hτ's : HasSubst τ' := hasSubst_of_constantCoeff_zero (fun m => (hτ' m).2)
  have key1 : ∀ f : MvPowerSeries (Fin n) P, subst τ0 (map iP (subst d f)) = subst τ' (map iP f) := by
    intro f
    rw [map_subst hds, subst_comp_subst_apply (hds.map iP) hτ0s]
  have hc0' : ∀ l, subst τ' (map iP (c0 l)) = τ0 l := by
    intro l
    rw [← key1, hdc, map_X, subst_X hτ0s]
  have hFd : subst d (subst c0 F) = F := by
    rw [subst_comp_subst_apply hcs hds]
    have : (fun s => subst d (c0 s)) = X := funext hdc
    rw [this, subst_self]; rfl
  set V := subst τ' (map iP G1) with hVdef
  have hWp : W ^ p = C (iP κ) * τ' i + V ^ p := by
    rw [hW, ← hFd, key1, hF, smul_eq_C_mul, map_add, map_mul, map_pow, map_C, map_X,
      subst_add hτ's, subst_mul hτ's, subst_pow hτ's, subst_C, subst_X hτ's]
  have hrne : iP r ≠ 0 := by
    rw [map_ne_zero]; rintro rfl; exact hκ (by rw [← hr, zero_pow hp0])
  set T := C (iP r)⁻¹ * (W - V) with hTdef
  have hTp : T ^ p = τ' i := by
    rw [hTdef, mul_pow, sub_pow_char, hWp, add_sub_cancel_right, ← map_pow, ← mul_assoc, ← map_mul,
      ← hr, map_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hrne), map_one, one_mul]
  set τ := Function.update τ' i T with hτdef
  have hτ : ∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0 := by
    intro m
    by_cases hm : m = i
    · subst hm
      rw [hτdef, Function.update_self]
      exact ⟨coeffsNormLeOne_of_pow p (by rw [hTp]; exact (hτ' m).1),
        constantCoeff_eq_zero_of_constantCoeff_pow_eq_zero p (by rw [hTp]; exact (hτ' m).2)⟩
    · rw [hτdef, Function.update_of_ne hm]; exact hτ' m
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero (fun m => (hτ m).2)
  have hsub : ∀ m, subst τ (map iP (substPowVar (R := P) p i m)) = τ' m := by
    intro m
    by_cases hm : m = i
    · subst hm
      simp only [substPowVar, if_true, map_pow, map_X]
      rw [subst_pow hτs, subst_X hτs, hτdef, Function.update_self, hTp]
    · simp only [substPowVar, if_neg hm, map_X]
      rw [subst_X hτs, hτdef, Function.update_of_ne hm]
  have key2 : ∀ f : MvPowerSeries (Fin n) P,
      subst τ (map iP (subst (substPowVar p i) f)) = subst τ' (map iP f) := by
    intro f
    rw [map_subst (hasSubst_substPowVar hp1), subst_comp_subst_apply ((hasSubst_substPowVar hp1).map iP) hτs]
    congr 1
    funext m
    exact hsub m
  refine ⟨τ, hτ, fun l => by rw [key2, hc0' l], ?_⟩
  rw [smul_eq_C_mul, map_add, map_mul, map_C, map_X, subst_add hτs, subst_mul hτs, subst_C,
    subst_X hτs, key2, ← hVdef, hτdef, Function.update_self, hTdef, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hrne, map_one, one_mul, sub_add_cancel]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution
