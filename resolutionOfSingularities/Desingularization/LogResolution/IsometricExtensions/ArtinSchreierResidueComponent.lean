import Desingularization.LogResolution.IsometricExtensions.CoeffCloseIntegralCoeffs
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} (p : ℕ) (a : Fin j)

noncomputable def updateMulAdd (m : ℕ) (J : Fin j →₀ ℕ) : Fin j →₀ ℕ := J.update a (p * J a + m)

noncomputable def updateMul (d : Fin j →₀ ℕ) : Fin j →₀ ℕ := d.update a (p * d a)

variable {p a}

lemma updateMulAdd_self (m : ℕ) (J : Fin j →₀ ℕ) : updateMulAdd p a m J a = p * J a + m := by
  classical simp [updateMulAdd, Finsupp.update_apply]

lemma updateMulAdd_of_ne {m : ℕ} {J : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : updateMulAdd p a m J s = J s := by
  classical simp [updateMulAdd, Finsupp.update_apply, h]

lemma updateMul_self (d : Fin j →₀ ℕ) : updateMul p a d a = p * d a := by
  classical simp [updateMul, Finsupp.update_apply]

lemma updateMul_of_ne {d : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : updateMul p a d s = d s := by
  classical simp [updateMul, Finsupp.update_apply, h]

lemma updateMul_zero : updateMul p a (0 : Fin j →₀ ℕ) = 0 := by
  ext s; by_cases h : s = a
  · subst h; simp [updateMul_self]
  · simp [updateMul_of_ne h]

lemma updateMul_add (d e : Fin j →₀ ℕ) : updateMul p a (d + e) = updateMul p a d + updateMul p a e := by
  ext s; by_cases h : s = a
  · subst h; simp only [updateMul_self, Finsupp.add_apply]; ring
  · simp [updateMul_of_ne h]

lemma updateMul_injective (hp : 0 < p) {d e : Fin j →₀ ℕ} (h : updateMul p a d = updateMul p a e) : d = e := by
  ext s; by_cases hs : s = a
  · subst hs; have := congrArg (fun f => f s) h; simp only [updateMul_self] at this
    exact Nat.eq_of_mul_eq_mul_left hp this
  · have := congrArg (fun f => f s) h; simpa [updateMul_of_ne hs] using this

lemma updateMulAdd_sub_single (m : ℕ) (J : Fin j →₀ ℕ) : updateMulAdd p a m J - Finsupp.single a m = updateMul p a J := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [updateMulAdd_self, updateMul_self]
  · simp [updateMulAdd_of_ne h, updateMul_of_ne h, Ne.symm h]

lemma single_le_updateMulAdd (m : ℕ) (J : Fin j →₀ ℕ) : Finsupp.single a m ≤ updateMulAdd p a m J := by
  classical
  intro s; by_cases h : s = a
  · subst h; simp [updateMulAdd_self]
  · simp [Ne.symm h]

lemma eq_updateMulAdd_of_sub_eq {m : ℕ} {K d : Fin j →₀ ℕ} (hK : Finsupp.single a m ≤ K)
    (h : K - Finsupp.single a m = updateMul p a d) : K = updateMulAdd p a m d := by
  classical
  ext s; have := congrArg (fun f => f s) h; have hs := hK s
  by_cases hsa : s = a
  · subst hsa; simp [updateMul_self, updateMulAdd_self] at this hs ⊢; omega
  · simpa [updateMulAdd_of_ne hsa, updateMul_of_ne hsa, Finsupp.single_apply, Ne.symm hsa] using this

lemma eq_and_eq_of_updateMulAdd_eq (hp : 0 < p) {m m' : ℕ} (hm : m < p) (hm' : m' < p) {J J' : Fin j →₀ ℕ}
    (h : updateMulAdd p a m J = updateMulAdd p a m' J') : m = m' ∧ J = J' := by
  have ha := congrArg (fun f => f a) h
  simp only [updateMulAdd_self] at ha
  have h1 : m = m' := by
    have e1 := Nat.add_mul_mod_self_left m p (J a)
    have e2 := Nat.add_mul_mod_self_left m' p (J' a)
    rw [Nat.mod_eq_of_lt hm] at e1; rw [Nat.mod_eq_of_lt hm'] at e2
    rw [← e1, ← e2, add_comm m, add_comm m', ha]
  subst h1
  refine ⟨rfl, ?_⟩
  ext s; by_cases hs : s = a
  · subst hs; have : p * J s = p * J' s := by omega
    exact Nat.eq_of_mul_eq_mul_left hp this
  · have := congrArg (fun f => f s) h; simpa [updateMulAdd_of_ne hs] using this

noncomputable def updateDiv (p : ℕ) (a : Fin j) (K : Fin j →₀ ℕ) : Fin j →₀ ℕ := K.update a (K a / p)

lemma updateMulAdd_updateDiv (K : Fin j →₀ ℕ) : updateMulAdd p a (K a % p) (updateDiv p a K) = K := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [updateMulAdd_self, updateDiv, Finsupp.update_apply, Nat.div_add_mod]
  · simp [updateMulAdd_of_ne h, updateDiv, Finsupp.update_apply, h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  {a : Fin j}

lemma norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma artinSchreierSubst_zero_self : artinSchreierSubst p a (0 : P) a = X a ^ p := by
  rw [artinSchreierSubst_self, zero_pow (by have := hp.out.two_le; omega), map_zero, zero_mul, sub_zero]

lemma artinSchreierSubst_zero_pow (s : Fin j) (n : ℕ) :
    artinSchreierSubst p a (0 : P) s ^ n = monomial (updateMul p a (Finsupp.single s n)) 1 := by
  classical
  by_cases h : s = a
  · subst h; rw [artinSchreierSubst_zero_self, ← pow_mul, X_pow_eq]
    have e : updateMul p s (Finsupp.single s n) = Finsupp.single s (p * n) := by
      ext t; by_cases ht : t = s
      · subst ht; simp [updateMul_self]
      · simp [updateMul_of_ne ht, Ne.symm ht]
    rw [e]
  · rw [artinSchreierSubst_of_ne p 0 h, X_pow_eq]
    have e : updateMul p a (Finsupp.single s n) = Finsupp.single s n := by
      ext t; by_cases ht : t = a
      · subst ht; simp [updateMul_self, h]
      · simp [updateMul_of_ne ht]
    rw [e]

lemma prod_artinSchreierSubst_zero_pow (d : Fin j →₀ ℕ) :
    (d.prod fun s e => artinSchreierSubst p a (0 : P) s ^ e) = monomial (updateMul p a d) 1 := by
  refine Finsupp.induction d ?_ ?_
  · simp [updateMul_zero, monomial_zero_one]
  · intro s n d _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s e => artinSchreierSubst p a (0 : P) s ^ e) (pow_zero _), ih,
      artinSchreierSubst_zero_pow, updateMul_add, monomial_mul_monomial, mul_one]

lemma constantCoeff_artinSchreierSubst_zero : ∀ m, constantCoeff (artinSchreierSubst p a (0 : P) m) = 0 := by
  intro m; by_cases h : m = a
  · subst h; rw [artinSchreierSubst_zero_self, map_pow, constantCoeff_X, zero_pow hp.out.ne_zero]
  · rw [artinSchreierSubst_of_ne p 0 h, constantCoeff_X]

lemma isAdmissibleSubst_artinSchreierSubst_zero : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a (0 : P)) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a (by simp)

lemma coeff_updateMul_comp_artinSchreierSubst_zero (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (updateMul p a d) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g) = coeff d g := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst constantCoeff_artinSchreierSubst_zero, coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_artinSchreierSubst_zero)]
  simp_rw [prod_artinSchreierSubst_zero_pow, coeff_monomial]
  rw [finsum_eq_single _ d]
  · simp
  · intro d' hd'; rw [if_neg]; · simp
    intro h; exact hd' (updateMul_injective hp.out.pos h).symm

lemma coeff_comp_artinSchreierSubst_zero_of_forall_ne (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (L : Fin j →₀ ℕ) (h : ∀ d, updateMul p a d ≠ L) :
    coeff L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g) = 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst constantCoeff_artinSchreierSubst_zero, coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_artinSchreierSubst_zero)]
  simp_rw [prod_artinSchreierSubst_zero_pow, coeff_monomial]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (Ne.symm (h d))]; simp

lemma coeff_updateMulAdd_comp_mul_X_pow (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (J : Fin j →₀ ℕ) :
    coeff (updateMulAdd p a m J) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g * X a ^ m) = coeff J g := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, if_pos (single_le_updateMulAdd m J), updateMulAdd_sub_single, coeff_updateMul_comp_artinSchreierSubst_zero,
    mul_one]

lemma coeff_comp_mul_X_pow_of_forall_ne (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (K : Fin j →₀ ℕ) (h : ∀ J, K ≠ updateMulAdd p a m J) :
    coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g * X a ^ m) = 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial]
  split_ifs with hK
  · rw [coeff_comp_artinSchreierSubst_zero_of_forall_ne g _ (fun d hd => h d (eq_updateMulAdd_of_sub_eq hK hd.symm)), zero_mul]
  · rfl

variable (p a) in
noncomputable def sumCompMulXPow (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ∑ m : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m) * X a ^ (m : ℕ)

variable (p a) in
noncomputable def residueComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun J => coeff (updateMulAdd p a m J) f

lemma coeff_residueComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff J (residueComponent p a f m) = coeff (updateMulAdd p a m J) f := rfl

lemma coeff_updateMulAdd_sumCompMulXPow (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff (updateMulAdd p a m J) (sumCompMulXPow p a (artinSchreierSubst p a 0) G) = coeff J (G m) := by
  rw [sumCompMulXPow, map_sum, Finset.sum_eq_single m]
  · exact coeff_updateMulAdd_comp_mul_X_pow _ _ _
  · intro m' _ hm'
    exact coeff_comp_mul_X_pow_of_forall_ne _ _ _ fun J' h => hm' (Fin.ext (eq_and_eq_of_updateMulAdd_eq hp.out.pos m.2 m'.2 h).1.symm)
  · simp

lemma residueComponent_sumCompMulXPow_artinSchreierSubst_zero (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) : residueComponent p a (sumCompMulXPow p a (artinSchreierSubst p a 0) G) m = G m := by
  ext J; rw [coeff_residueComponent, coeff_updateMulAdd_sumCompMulXPow]

lemma sumCompMulXPow_artinSchreierSubst_zero_residueComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : sumCompMulXPow p a (artinSchreierSubst p a 0) (residueComponent p a f) = f := by
  ext K
  have hm : K a % p < p := Nat.mod_lt _ hp.out.pos
  have := coeff_updateMulAdd_sumCompMulXPow (a := a) (residueComponent p a f) ⟨K a % p, hm⟩ (updateDiv p a K)
  have e : updateMulAdd p a ((⟨K a % p, hm⟩ : Fin p) : ℕ) (updateDiv p a K) = K := updateMulAdd_updateDiv K
  rw [e] at this
  rw [this, coeff_residueComponent, e]

lemma hasBoundedCoeffs_residueComponent {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (residueComponent p a f m) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun J => by rw [coeff_residueComponent]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _⟩

lemma supNorm_residueComponent_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.supNorm (residueComponent p a f m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun J => by rw [coeff_residueComponent]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _

lemma hasBoundedCoeffs_sumCompMulXPow {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sumCompMulXPow p a τ G) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun m _ =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _)

lemma supNorm_sumCompMulXPow_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ M) : Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a τ G) ≤ M := by
  classical
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hM0 fun K => ?_
  rw [sumCompMulXPow, map_sum]
  refine norm_sum_le_of_forall_norm_le _ _ hM0 fun m _ => ?_
  have h1 : ∀ I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m))‖ ≤ M := fun I =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) I).trans
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτ le_rfl zero_le_one (hG m)).trans (hM m))
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hM0 zero_le_one h1 (hasIntegralCoeffs_pow (hasIntegralCoeffs_X a) _) K

lemma supNorm_le_supNorm_sumCompMulXPow_artinSchreierSubst_zero {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) (m : Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a 0) G) := by
  conv_lhs => rw [← residueComponent_sumCompMulXPow_artinSchreierSubst_zero (a := a) G m]
  exact supNorm_residueComponent_le (hasBoundedCoeffs_sumCompMulXPow isAdmissibleSubst_artinSchreierSubst_zero hG) m

lemma coeffClose_artinSchreierSubst {π : P} (m : Fin j) :
    CoeffClose (‖π‖ ^ (p - 1)) (artinSchreierSubst p a π m) (artinSchreierSubst p a 0 m) := by
  classical
  intro I
  by_cases h : m = a
  · subst h
    rw [artinSchreierSubst_self, artinSchreierSubst_zero_self, sub_sub_cancel_left, map_neg, norm_neg, coeff_C_mul, norm_mul,
      norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hasIntegralCoeffs_X m I)
  · rw [artinSchreierSubst_of_ne p π h, artinSchreierSubst_of_ne p 0 h, sub_self, map_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) _

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower
