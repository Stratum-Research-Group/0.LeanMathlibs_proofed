import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AlternatingSum
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {σ : Type*} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_finsum_le {ι : Type*} {g : ι → P} {C : ℝ} (hC : 0 ≤ C) (h : ∀ d, ‖g d‖ ≤ C) :
    ‖∑ᶠ d, g d‖ ≤ C := by
  classical
  by_cases hs : (Function.support g).Finite
  · rw [finsum_eq_sum g hs]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i
  · rw [finsum_of_infinite_support hs, norm_zero]; exact hC

def IsAdmissibleSeries (ρ : ℝ) (N : ℕ) (F : MvPowerSeries (Option σ) P) : Prop :=
  ∀ e : Option σ →₀ ℕ, ‖MvPowerSeries.coeff e F‖ ≤ 1 ∧
    (0 < e none → e none ≤ N → ‖MvPowerSeries.coeff e F‖ ≤ ρ)

lemma isGood_one {ρ : ℝ} {N : ℕ} (hρ : 0 ≤ ρ) : IsAdmissibleSeries ρ N (1 : MvPowerSeries (Option σ) P) := by
  classical
  intro e
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp [hρ]

lemma IsAdmissibleSeries.mul {ρ : ℝ} {N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {F G : MvPowerSeries (Option σ) P}
    (hF : IsAdmissibleSeries ρ N F) (hG : IsAdmissibleSeries ρ N G) : IsAdmissibleSeries ρ N (F * G) := by
  classical
  intro e
  rw [MvPowerSeries.coeff_mul]
  constructor
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hF _).1 (norm_nonneg _) (hG _).1
  · intro h0 hN
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hs : x.1 none + x.2 none = e none := by rw [← hx]; rfl
    rw [norm_mul]
    by_cases h1 : 0 < x.1 none
    · calc ‖MvPowerSeries.coeff x.1 F‖ * ‖MvPowerSeries.coeff x.2 G‖ ≤ ρ * 1 :=
            mul_le_mul ((hF _).2 h1 (by omega)) (hG _).1 (norm_nonneg _) hρ0
        _ = ρ := mul_one ρ
    · calc ‖MvPowerSeries.coeff x.1 F‖ * ‖MvPowerSeries.coeff x.2 G‖ ≤ 1 * ρ :=
            mul_le_mul (hF _).1 ((hG _).2 (by omega) (by omega)) (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ

lemma IsAdmissibleSeries.pow {ρ : ℝ} {N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {F : MvPowerSeries (Option σ) P}
    (hF : IsAdmissibleSeries ρ N F) (k : ℕ) : IsAdmissibleSeries ρ N (F ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isGood_one hρ0
  | succ k ih => rw [pow_succ]; exact ih.mul hρ0 hρ1 hF

lemma isGood_prod {ρ : ℝ} {N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Option σ) P) (h : ∀ i ∈ s, IsAdmissibleSeries ρ N (F i)) : IsAdmissibleSeries ρ N (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isGood_one hρ0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hρ0 hρ1
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma coeff_ringEquiv_symm (F : PowerSeries (GlobalFrames.series j P)) (e : Option (Fin j) →₀ ℕ) :
    MvPowerSeries.coeff e ((MvPowerSeries.optionEquivLeft (Fin j) P).symm F) =
      MvPowerSeries.coeff e.some (PowerSeries.coeff (e none) F) := by
  have := MvPowerSeries.coeff_coeff_optionEquivLeft
    ((MvPowerSeries.optionEquivLeft (Fin j) P).symm F) (e none) e.some
  rw [AlgEquiv.apply_symm_apply] at this
  rw [this, Finsupp.optionElim_some]

noncomputable def algebraSubstitution (w : Fin j → PowerSeries (GlobalFrames.series j P)) (c : Fin j → P) (i : Fin j) :
    MvPowerSeries (Option (Fin j)) P :=
  (MvPowerSeries.optionEquivLeft (Fin j) P).symm (w i - PowerSeries.C (MvPowerSeries.C (c i)))

variable (w : Fin j → PowerSeries (GlobalFrames.series j P)) (c : Fin j → P)
  (hw0 : ∀ i, PowerSeries.coeff 0 (w i) = MvPowerSeries.C (c i) + MvPowerSeries.X i)

include hw0 in
lemma constantCoeff_subst (i : Fin j) : MvPowerSeries.constantCoeff (algebraSubstitution w c i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, algebraSubstitution, coeff_ringEquiv_symm]
  simp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]; simp

include hw0 in
lemma hasSubst_subst : MvPowerSeries.HasSubst (algebraSubstitution w c) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_subst w c hw0)

noncomputable def substitutionMap : GlobalFrames.series j P →+* PowerSeries (GlobalFrames.series j P) :=
  (MvPowerSeries.optionEquivLeft (Fin j) P).toRingHom.comp
    (MvPowerSeries.substAlgHom (hasSubst_subst w c hw0)).toRingHom

lemma substMap_apply (f : GlobalFrames.series j P) :
    substitutionMap w c hw0 f = (MvPowerSeries.optionEquivLeft (Fin j) P)
      (MvPowerSeries.subst (algebraSubstitution w c) f) := by
  simp [substitutionMap, MvPowerSeries.coe_substAlgHom]

lemma substMap_C (a : P) : substitutionMap w c hw0 (MvPowerSeries.C a) = PowerSeries.C (MvPowerSeries.C a) := by
  rw [substMap_apply, MvPowerSeries.subst_C]; simp

lemma substMap_X (i : Fin j) :
    substitutionMap w c hw0 (MvPowerSeries.X i) = w i - PowerSeries.C (MvPowerSeries.C (c i)) := by
  rw [substMap_apply, MvPowerSeries.subst_X (hasSubst_subst w c hw0)]; simp [algebraSubstitution]

lemma substMap_taylor (i : Fin j) :
    substitutionMap w c hw0 (MvPowerSeries.C (c i) + MvPowerSeries.X i) = w i := by
  rw [map_add, substMap_C, substMap_X]; ring

lemma coeff_coeff_substMap (f : GlobalFrames.series j P) (n : ℕ) (I : Fin j →₀ ℕ) :
    MvPowerSeries.coeff I (PowerSeries.coeff n (substitutionMap w c hw0 f)) =
      ∑ᶠ d, MvPowerSeries.coeff d f •
        MvPowerSeries.coeff (I.optionElim n) (d.prod fun s e => (algebraSubstitution w c s) ^ e) := by
  rw [substMap_apply, MvPowerSeries.coeff_coeff_optionEquivLeft,
    MvPowerSeries.coeff_subst (hasSubst_subst w c hw0)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable (w : Fin j → PowerSeries (GlobalFrames.series j P)) (c : Fin j → P)
  (hw0 : ∀ i, PowerSeries.coeff 0 (w i) = MvPowerSeries.C (c i) + MvPowerSeries.X i)

lemma coeff_subst (i : Fin j) (e : Option (Fin j) →₀ ℕ) :
    MvPowerSeries.coeff e (algebraSubstitution w c i) = if e none = 0 then
      MvPowerSeries.coeff e.some (PowerSeries.coeff 0 (w i)) - MvPowerSeries.coeff e.some
        (MvPowerSeries.C (c i)) else MvPowerSeries.coeff e.some (PowerSeries.coeff (e none) (w i)) := by
  rw [algebraSubstitution, coeff_ringEquiv_symm, map_sub, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

include hw0 in
lemma isGood_subst (hw1 : ∀ i n I, 0 < n → ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ 1)
    {ρ : ℝ} {N : ℕ} (hρ : ∀ i n I, 0 < n → n ≤ N →
      ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ ρ) (i : Fin j) :
    IsAdmissibleSeries ρ N (algebraSubstitution w c i) := by
  classical
  intro e
  rw [coeff_subst]
  split_ifs with h
  · rw [hw0, map_add, add_sub_cancel_left, MvPowerSeries.coeff_X]
    refine ⟨?_, fun h' => absurd h (by omega)⟩
    split_ifs <;> simp
  · exact ⟨hw1 i _ _ (by omega), fun h1 h2 => hρ i _ _ h1 h2⟩

include hw0 in
lemma norm_coeff_substMap_le (hw1 : ∀ i n I, 0 < n → ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {N : ℕ} (hρ : ∀ i n I, 0 < n → n ≤ N →
      ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ ρ)
    {f : GlobalFrames.series j P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ C)
    (n : ℕ) (I : Fin j →₀ ℕ) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (substitutionMap w c hw0 f))‖ ≤ C ∧
      (0 < n → n ≤ N → ‖MvPowerSeries.coeff I (PowerSeries.coeff n (substitutionMap w c hw0 f))‖ ≤ C * ρ) := by
  have hg : ∀ d : Fin j →₀ ℕ, IsAdmissibleSeries ρ N (d.prod fun s e => (algebraSubstitution w c s) ^ e) := fun d =>
    isGood_prod hρ0 hρ1 _ _ fun s _ => (isGood_subst w c hw0 hw1 hρ s).pow hρ0 hρ1 _
  rw [coeff_coeff_substMap]
  constructor
  · refine norm_finsum_le hC fun d => ?_
    rw [smul_eq_mul, norm_mul]
    calc _ ≤ C * 1 := mul_le_mul (hf d) (hg d _).1 (norm_nonneg _) hC
      _ = C := mul_one C
  · intro h0 hN
    refine norm_finsum_le (mul_nonneg hC hρ0) fun d => ?_
    rw [smul_eq_mul, norm_mul]
    refine mul_le_mul (hf d) ((hg d _).2 ?_ ?_) (norm_nonneg _) hC <;>
      rw [Finsupp.optionElim_apply_none] <;> assumption

lemma constantCoeff_substMap (f : GlobalFrames.series j P) : PowerSeries.coeff 0 (substitutionMap w c hw0 f) = f := by
  classical
  ext I
  rw [coeff_coeff_substMap]
  let κ : MvPowerSeries (Option (Fin j)) P →+* GlobalFrames.series j P :=
    (PowerSeries.constantCoeff).comp (MvPowerSeries.optionEquivLeft (Fin j) P).toRingHom
  have hκ : ∀ F, MvPowerSeries.coeff (I.optionElim 0) F = MvPowerSeries.coeff I (κ F) := by
    intro F
    rw [← MvPowerSeries.coeff_coeff_optionEquivLeft]; simp [κ]
  have hκA : ∀ s, κ (algebraSubstitution w c s) = MvPowerSeries.X s := by
    intro s
    show PowerSeries.constantCoeff (MvPowerSeries.optionEquivLeft (Fin j) P
      ((MvPowerSeries.optionEquivLeft (Fin j) P).symm _)) = _
    rw [AlgEquiv.apply_symm_apply, map_sub, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]; ring
  have hm : ∀ d : Fin j →₀ ℕ, MvPowerSeries.coeff (I.optionElim 0)
      (d.prod fun s e => (algebraSubstitution w c s) ^ e) = if d = I then 1 else 0 := by
    intro d
    rw [hκ, Finsupp.prod, map_prod]
    simp only [map_pow, hκA]
    have : (∏ s ∈ d.support, (MvPowerSeries.X s : GlobalFrames.series j P) ^ d s) =
        ((MvPolynomial.monomial d (1 : P) : MvPolynomial (Fin j) P) : GlobalFrames.series j P) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_pow]
      simp
    rw [this, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]
  simp only [hm, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ I (fun d hd => if_neg hd), if_pos rfl]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
