import Desingularization.CompleteValuedFields.SubstAlgHom

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ρ : ℝ} {τ : Fin j → Polydisc.PolydiscSeries j P}

lemma eq_zero_of_norm_le_mul_pow {x : P} {A : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ N, ‖x‖ ≤ A * ρ ^ N) : x = 0 := by
  rw [← norm_le_zero_iff]
  have ht : Tendsto (fun k : ℕ => A * ρ ^ k) atTop (𝓝 (A * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul A
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht h

lemma norm_evalTsum_le_of_isCoeffBoundedPow {a : Fin j → P} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {C : ℝ}
    (hC : 0 ≤ C) {n : ℕ} {g : Polydisc.PolydiscSeries j P} (hg : IsCoeffBoundedPow ρ C n g) : ‖evalTsum a g‖ ≤ C * ρ ^ n := by
  rw [evalTsum_eq]
  refine norm_tsum_le_of_forall_norm_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  rw [norm_mul]
  calc ‖coeff I g‖ * ‖monomialEval a I‖ ≤ (C * ρ ^ (n - I.degree)) * ρ ^ I.degree :=
        mul_le_mul (hg I) (norm_monomialEval_le_pow_degree hρ0 ha I) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hρ0 _))
    _ = C * ρ ^ ((n - I.degree) + I.degree) := by rw [pow_add]; ring
    _ ≤ C * ρ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hC

noncomputable def evalAlgHom (a : Fin j → P) (ha : Polydisc.InOpenUnitPolydisc a) : boundedSeries (Fin j) P →ₐ[P] P where
  toFun f := evalTsum a f
  map_one' := evalTsum_one a
  map_mul' f g := evalTsum_mul ha f.2 g.2
  map_zero' := evalTsum_zero a
  map_add' f g := evalTsum_add ha f.2 g.2
  commutes' c := by
    show evalTsum a (algebraMap P (Polydisc.PolydiscSeries j P) c) = _
    rw [algebraMap_mvPowerSeries_eq_C, evalTsum_C]; rfl

lemma evalTsum_coe (a : Fin j → P) (p : MvPolynomial (Fin j) P) :
    evalTsum a (p : Polydisc.PolydiscSeries j P) = MvPolynomial.aeval a p := by
  rw [evalTsum_eq, tsum_eq_sum (s := p.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe, Algebra.algebraMap_self, RingHom.id_apply]; rfl

lemma evalTsum_aeval {a : Fin j → P} (ha : Polydisc.InOpenUnitPolydisc a) {σ' : Fin j → Polydisc.PolydiscSeries j P}
    (hσ : ∀ m, HasBoundedCoeffs (σ' m)) (p : MvPolynomial (Fin j) P) :
    evalTsum a (MvPolynomial.aeval σ' p) = MvPolynomial.aeval (fun m => evalTsum a (σ' m)) p := by
  let s : Fin j → boundedSeries (Fin j) P := fun m => ⟨σ' m, hσ m⟩
  have h1 : MvPolynomial.aeval σ' p = (boundedSeries (Fin j) P).val (MvPolynomial.aeval s p) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h1]
  exact MvPolynomial.comp_aeval_apply (f := s) (φ := evalAlgHom a ha) (p := p)

lemma norm_evalTsum_apply_le (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ ≤ ρ) (m : Fin j) : ‖evalTsum a (τ m)‖ ≤ ρ := by
  simpa using norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1 ha zero_le_one (isCoeffBoundedPow_of_isAdmissibleSubst hτ m)

theorem evalTsum_comp (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ ≤ ρ) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    evalTsum a (Polydisc.comp τ f) = evalTsum (fun m => evalTsum a (τ m)) f := by
  set b : Fin j → P := fun m => evalTsum a (τ m) with hbdef
  have hb : ∀ m, ‖b m‖ ≤ ρ := norm_evalTsum_apply_le hτ hρ0 hρ1.le ha
  have ha' : Polydisc.InOpenUnitPolydisc a := fun m => (ha m).trans_lt hρ1
  have hb' : ∀ m, ‖b m‖ < 1 := fun m => (hb m).trans_lt hρ1
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  refine eq_zero_of_norm_le_mul_pow (A := supNorm f) hρ0 hρ1 (fun N => ?_)
  set p : Polydisc.PolydiscSeries j P := (truncBox N f : Polydisc.PolydiscSeries j P) with hp
  set r := f - p with hr
  have hpB : HasBoundedCoeffs p := hasBoundedCoeffs_truncBox hf N
  have hrB : HasBoundedCoeffs r := hasBoundedCoeffs_sub_truncBox hf N
  have hfr : f = p + r := by rw [hr, add_sub_cancel]
  have hrF : IsCoeffBoundedPow ρ (supNorm f) (N + 1) r :=
    isCoeffBoundedPow_of_hasOrderAtLeast (fun I => (norm_coeff_sub_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I)) (hasOrderAtLeast_sub_truncBox N f) hρ0
  have e1 : evalTsum a (Polydisc.comp τ f) = MvPolynomial.aeval b (truncBox N f) + evalTsum a (Polydisc.comp τ r) := by
    rw [← evalTsum_aeval ha' hτ.hasBoundedCoeffs, ← comp_coe, ← hp,
      ← evalTsum_add ha' (hasBoundedCoeffs_comp hτ hρ0 hρ1.le hpB) (hasBoundedCoeffs_comp hτ hρ0 hρ1.le hrB),
      ← comp_add hτ hρ0 hρ1 hpB hrB, ← hfr]
  have e2 : evalTsum b f = MvPolynomial.aeval b (truncBox N f) + evalTsum b r := by
    rw [← evalTsum_coe, ← hp, ← evalTsum_add hb' hpB hrB, ← hfr]
  rw [e1, e2, add_sub_add_left_eq_sub]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le ha hA (isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA hrF)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ N)) hA)
  · rw [norm_neg]
    exact (norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hb hA hrF).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ N)) hA)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def translateSubst (a : Fin j → P) : Fin j → Polydisc.PolydiscSeries j P := fun m => C (a m) + X m

lemma isAdmissibleSubst_translateSubst {ρ : ℝ} {a : Fin j → P} (hρ1 : ρ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ ρ) : IsAdmissibleSubst ρ (translateSubst a) :=
  fun m => ⟨fun J => by
    rw [translateSubst, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [coeff_C]; split_ifs
      · exact (ha m).trans hρ1
      · simp
    · rw [coeff_X]; split_ifs <;> simp, by
    rw [translateSubst, map_add, constantCoeff_C, constantCoeff_X, add_zero]; exact ha m⟩

variable [CompleteSpace P]

lemma exists_lt_one_norm_le_of_two_inOpenUnitPolydisc {a b : Fin j → P} (ha : Polydisc.InOpenUnitPolydisc a) (hb : Polydisc.InOpenUnitPolydisc b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ (∀ m, ‖a m‖ ≤ ρ) ∧ ∀ m, ‖b m‖ ≤ ρ := by
  obtain ⟨ρ₁, h0, h1, h⟩ := exists_lt_one_forall_norm_le ha
  obtain ⟨ρ₂, h0', h1', h'⟩ := exists_lt_one_forall_norm_le hb
  exact ⟨max ρ₁ ρ₂, le_max_of_le_left h0, max_lt h1 h1', fun m => (h m).trans (le_max_left _ _),
    fun m => (h' m).trans (le_max_right _ _)⟩

theorem evalTsum_comp_translateSubst {a b : Fin j → P} (ha : Polydisc.InOpenUnitPolydisc a) (hb : Polydisc.InOpenUnitPolydisc b) {f : Polydisc.PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) : evalTsum b (Polydisc.comp (translateSubst a) f) = evalTsum (fun m => a m + b m) f := by
  obtain ⟨ρ, h0, h1, hra, hrb⟩ := exists_lt_one_norm_le_of_two_inOpenUnitPolydisc ha hb
  rw [evalTsum_comp (isAdmissibleSubst_translateSubst h1.le hra) h0 h1 hrb hf]
  congr 1; funext m
  rw [translateSubst, evalTsum_add hb (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), evalTsum_C, evalTsum_X]

theorem comp_translateSubst_neg {a : Fin j → P} (ha : Polydisc.InOpenUnitPolydisc a) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    Polydisc.comp (translateSubst fun m => -a m) (Polydisc.comp (translateSubst a) f) = f := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_lt_one_forall_norm_le ha
  have hr' : ∀ m, ‖(fun m => -a m) m‖ ≤ ρ := fun m => by simpa using hr m
  rw [comp_comp (isAdmissibleSubst_translateSubst h1.le hr') (isAdmissibleSubst_translateSubst h1.le hr) h0 h1 hf]
  convert comp_X_self f using 2
  funext m
  rw [translateSubst, comp_add (isAdmissibleSubst_translateSubst h1.le hr') h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, translateSubst, map_neg]
  ring

theorem hasBoundedCoeffs_comp_translateSubst {a : Fin j → P} (ha : Polydisc.InOpenUnitPolydisc a) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    HasBoundedCoeffs (Polydisc.comp (translateSubst a) f) := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_lt_one_forall_norm_le ha
  exact hasBoundedCoeffs_comp (isAdmissibleSubst_translateSubst h1.le hr) h0 h1.le hf

theorem supNorm_comp_translateSubst {a : Fin j → P} (ha : Polydisc.InOpenUnitPolydisc a) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    supNorm (Polydisc.comp (translateSubst a) f) = supNorm f := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_lt_one_forall_norm_le ha
  have hr' : ∀ m, ‖(fun m => -a m) m‖ ≤ ρ := fun m => by simpa using hr m
  apply le_antisymm (supNorm_comp_le (isAdmissibleSubst_translateSubst h1.le hr) h0 h1.le hf)
  conv_lhs => rw [← comp_translateSubst_neg ha hf]
  exact supNorm_comp_le (isAdmissibleSubst_translateSubst h1.le hr') h0 h1.le (hasBoundedCoeffs_comp_translateSubst ha hf)

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
