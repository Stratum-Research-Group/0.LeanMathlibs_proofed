import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CompositionHom
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P}

lemma eq_zero_of_norm_le_pow {x : P} {A : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ N, ‖x‖ ≤ A * ρ ^ N) : x = 0 := by
  rw [← norm_le_zero_iff]
  have ht : Tendsto (fun k : ℕ => A * ρ ^ k) atTop (𝓝 (A * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul A
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht h

lemma norm_evalAt_of_mem_filtration {a : Fin j → P} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {C : ℝ}
    (hC : 0 ≤ C) {n : ℕ} {g : GlobalFrames.series j P} (hg : filtration ρ C n g) : ‖evalAt a g‖ ≤ C * ρ ^ n := by
  rw [eval_eq_tsum]
  refine norm_tsum_le_of_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  rw [norm_mul]
  calc ‖coeff I g‖ * ‖monomial a I‖ ≤ (C * ρ ^ (n - I.degree)) * ρ ^ I.degree :=
        mul_le_mul (hg I) (norm_monomial_le hρ0 ha I) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hρ0 _))
    _ = C * ρ ^ ((n - I.degree) + I.degree) := by rw [pow_add]; ring
    _ ≤ C * ρ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hC

noncomputable def evalHom (a : Fin j → P) (ha : GlobalFrames.IsInDomain a) : bounded (Fin j) P →ₐ[P] P where
  toFun f := evalAt a f
  map_one' := eval_one a
  map_mul' f g := eval_mul ha f.2 g.2
  map_zero' := eval_zero a
  map_add' f g := eval_add ha f.2 g.2
  commutes' c := by
    show evalAt a (algebraMap P (GlobalFrames.series j P) c) = _
    rw [algebraMap_powerSeries, eval_C]; rfl

lemma evalAt_coe (a : Fin j → P) (p : MvPolynomial (Fin j) P) :
    evalAt a (p : GlobalFrames.series j P) = MvPolynomial.aeval a p := by
  rw [eval_eq_tsum, tsum_eq_sum (s := p.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe, Algebra.algebraMap_self, RingHom.id_apply]; rfl

lemma evalAt_aeval {a : Fin j → P} (ha : GlobalFrames.IsInDomain a) {σ' : Fin j → GlobalFrames.series j P}
    (hσ : ∀ m, IsBounded (σ' m)) (p : MvPolynomial (Fin j) P) :
    evalAt a (MvPolynomial.aeval σ' p) = MvPolynomial.aeval (fun m => evalAt a (σ' m)) p := by
  let s : Fin j → bounded (Fin j) P := fun m => ⟨σ' m, hσ m⟩
  have h1 : MvPolynomial.aeval σ' p = (bounded (Fin j) P).val (MvPolynomial.aeval s p) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h1]
  exact MvPolynomial.comp_aeval_apply (f := s) (φ := evalHom a ha) (p := p)

lemma norm_evalAt_le (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ ≤ ρ) (m : Fin j) : ‖evalAt a (τ m)‖ ≤ ρ := by
  simpa using norm_evalAt_of_mem_filtration hρ0 hρ1 ha zero_le_one (mem_filtration_tau hτ m)

theorem evalAt_comp (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ ≤ ρ) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    evalAt a (GlobalFrames.comparison τ f) = evalAt (fun m => evalAt a (τ m)) f := by
  set b : Fin j → P := fun m => evalAt a (τ m) with hbdef
  have hb : ∀ m, ‖b m‖ ≤ ρ := norm_evalAt_le hτ hρ0 hρ1.le ha
  have ha' : GlobalFrames.IsInDomain a := fun m => (ha m).trans_lt hρ1
  have hb' : ∀ m, ‖b m‖ < 1 := fun m => (hb m).trans_lt hρ1
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  refine eq_zero_of_norm_le_pow (A := supNorm f) hρ0 hρ1 (fun N => ?_)
  set p : GlobalFrames.series j P := (truncate N f : GlobalFrames.series j P) with hp
  set r := f - p with hr
  have hpB : IsBounded p := isBounded_trunc hf N
  have hrB : IsBounded r := hasBoundedCoeffs_sub_truncate hf N
  have hfr : f = p + r := by rw [hr, add_sub_cancel]
  have hrF : filtration ρ (supNorm f) (N + 1) r :=
    mem_filtration_of_support (fun I => (norm_coeff_sub_trunc_le N f I).trans (norm_coeff_le_supNorm hf I)) (support_sub_trunc N f) hρ0
  have e1 : evalAt a (GlobalFrames.comparison τ f) = MvPolynomial.aeval b (truncate N f) + evalAt a (GlobalFrames.comparison τ r) := by
    rw [← evalAt_aeval ha' hτ.isBounded, ← comp_coe, ← hp,
      ← eval_add ha' (hasBoundedCoeffs_comp hτ hρ0 hρ1.le hpB) (hasBoundedCoeffs_comp hτ hρ0 hρ1.le hrB),
      ← comp_add hτ hρ0 hρ1 hpB hrB, ← hfr]
  have e2 : evalAt b f = MvPolynomial.aeval b (truncate N f) + evalAt b r := by
    rw [← evalAt_coe, ← hp, ← eval_add hb' hpB hrB, ← hfr]
  rw [e1, e2, add_sub_add_left_eq_sub]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_evalAt_of_mem_filtration hρ0 hρ1.le ha hA (mem_filtration_comp hτ hρ0 hρ1.le hA hrF)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ N)) hA)
  · rw [norm_neg]
    exact (norm_evalAt_of_mem_filtration hρ0 hρ1.le hb hA hrF).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ N)) hA)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def recenter (a : Fin j → P) : Fin j → GlobalFrames.series j P := fun m => C (a m) + X m

lemma isAdmissible_recenter {ρ : ℝ} {a : Fin j → P} (hρ1 : ρ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ ρ) : IsAdmissible ρ (recenter a) :=
  fun m => ⟨fun J => by
    rw [recenter, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [coeff_C]; split_ifs
      · exact (ha m).trans hρ1
      · simp
    · rw [coeff_X]; split_ifs <;> simp, by
    rw [recenter, map_add, constantCoeff_C, constantCoeff_X, add_zero]; exact ha m⟩

variable [CompleteSpace P]

lemma exists_radius_of_large {a b : Fin j → P} (ha : GlobalFrames.IsInDomain a) (hb : GlobalFrames.IsInDomain b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ (∀ m, ‖a m‖ ≤ ρ) ∧ ∀ m, ‖b m‖ ≤ ρ := by
  obtain ⟨ρ₁, h0, h1, h⟩ := exists_radius ha
  obtain ⟨ρ₂, h0', h1', h'⟩ := exists_radius hb
  exact ⟨max ρ₁ ρ₂, le_max_of_le_left h0, max_lt h1 h1', fun m => (h m).trans (le_max_left _ _),
    fun m => (h' m).trans (le_max_right _ _)⟩

theorem evalAt_recenter {a b : Fin j → P} (ha : GlobalFrames.IsInDomain a) (hb : GlobalFrames.IsInDomain b) {f : GlobalFrames.series j P}
    (hf : IsBounded f) : evalAt b (GlobalFrames.comparison (recenter a) f) = evalAt (fun m => a m + b m) f := by
  obtain ⟨ρ, h0, h1, hra, hrb⟩ := exists_radius_of_large ha hb
  rw [evalAt_comp (isAdmissible_recenter h1.le hra) h0 h1 hrb hf]
  congr 1; funext m
  rw [recenter, eval_add hb (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), eval_C, eval_X]

theorem comp_recenter_neg {a : Fin j → P} (ha : GlobalFrames.IsInDomain a) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    GlobalFrames.comparison (recenter fun m => -a m) (GlobalFrames.comparison (recenter a) f) = f := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius ha
  have hr' : ∀ m, ‖(fun m => -a m) m‖ ≤ ρ := fun m => by simpa using hr m
  rw [comp_comp (isAdmissible_recenter h1.le hr') (isAdmissible_recenter h1.le hr) h0 h1 hf]
  convert comp_X_eq_self f using 2
  funext m
  rw [recenter, comp_add (isAdmissible_recenter h1.le hr') h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, recenter, map_neg]
  ring

theorem isBounded_recenter {a : Fin j → P} (ha : GlobalFrames.IsInDomain a) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    IsBounded (GlobalFrames.comparison (recenter a) f) := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius ha
  exact hasBoundedCoeffs_comp (isAdmissible_recenter h1.le hr) h0 h1.le hf

theorem supNorm_recenter {a : Fin j → P} (ha : GlobalFrames.IsInDomain a) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    supNorm (GlobalFrames.comparison (recenter a) f) = supNorm f := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius ha
  have hr' : ∀ m, ‖(fun m => -a m) m‖ ≤ ρ := fun m => by simpa using hr m
  apply le_antisymm (supNorm_comp_le (isAdmissible_recenter h1.le hr) h0 h1.le hf)
  conv_lhs => rw [← comp_recenter_neg ha hf]
  exact supNorm_comp_le (isAdmissible_recenter h1.le hr') h0 h1.le (isBounded_recenter ha hf)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
