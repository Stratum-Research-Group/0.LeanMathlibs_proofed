import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeries
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} (p : ℕ) (a : Fin j)

noncomputable def embedding (m : ℕ) (J : Fin j →₀ ℕ) : Fin j →₀ ℕ := J.update a (p * J a + m)

noncomputable def scalar (d : Fin j →₀ ℕ) : Fin j →₀ ℕ := d.update a (p * d a)

variable {p a}

lemma embedding_self (m : ℕ) (J : Fin j →₀ ℕ) : embedding p a m J a = p * J a + m := by
  classical simp [embedding, Finsupp.update_apply]

lemma embedding_ne {m : ℕ} {J : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : embedding p a m J s = J s := by
  classical simp [embedding, Finsupp.update_apply, h]

lemma scale_self (d : Fin j →₀ ℕ) : scalar p a d a = p * d a := by
  classical simp [scalar, Finsupp.update_apply]

lemma scale_ne {d : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : scalar p a d s = d s := by
  classical simp [scalar, Finsupp.update_apply, h]

lemma scale_zero : scalar p a (0 : Fin j →₀ ℕ) = 0 := by
  ext s; by_cases h : s = a
  · subst h; simp [scale_self]
  · simp [scale_ne h]

lemma scale_add (d e : Fin j →₀ ℕ) : scalar p a (d + e) = scalar p a d + scalar p a e := by
  ext s; by_cases h : s = a
  · subst h; simp only [scale_self, Finsupp.add_apply]; ring
  · simp [scale_ne h]

lemma scale_injective (hp : 0 < p) {d e : Fin j →₀ ℕ} (h : scalar p a d = scalar p a e) : d = e := by
  ext s; by_cases hs : s = a
  · subst hs; have := congrArg (fun f => f s) h; simp only [scale_self] at this
    exact Nat.eq_of_mul_eq_mul_left hp this
  · have := congrArg (fun f => f s) h; simpa [scale_ne hs] using this

lemma embedding_sub (m : ℕ) (J : Fin j →₀ ℕ) : embedding p a m J - Finsupp.single a m = scalar p a J := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [embedding_self, scale_self]
  · simp [embedding_ne h, scale_ne h, Ne.symm h]

lemma single_le_embedding (m : ℕ) (J : Fin j →₀ ℕ) : Finsupp.single a m ≤ embedding p a m J := by
  classical
  intro s; by_cases h : s = a
  · subst h; simp [embedding_self]
  · simp [Ne.symm h]

lemma eq_embedding_of_sub {m : ℕ} {K d : Fin j →₀ ℕ} (hK : Finsupp.single a m ≤ K)
    (h : K - Finsupp.single a m = scalar p a d) : K = embedding p a m d := by
  classical
  ext s; have := congrArg (fun f => f s) h; have hs := hK s
  by_cases hsa : s = a
  · subst hsa; simp [scale_self, embedding_self] at this hs ⊢; omega
  · simpa [embedding_ne hsa, scale_ne hsa, Finsupp.single_apply, Ne.symm hsa] using this

lemma embedding_injective (hp : 0 < p) {m m' : ℕ} (hm : m < p) (hm' : m' < p) {J J' : Fin j →₀ ℕ}
    (h : embedding p a m J = embedding p a m' J') : m = m' ∧ J = J' := by
  have ha := congrArg (fun f => f a) h
  simp only [embedding_self] at ha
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
  · have := congrArg (fun f => f s) h; simpa [embedding_ne hs] using this

noncomputable def decomposition (p : ℕ) (a : Fin j) (K : Fin j →₀ ℕ) : Fin j →₀ ℕ := K.update a (K a / p)

lemma embedding_decreasing (K : Fin j →₀ ℕ) : embedding p a (K a % p) (decomposition p a K) = K := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [embedding_self, decomposition, Finsupp.update_apply, Nat.div_add_mod]
  · simp [embedding_ne h, decomposition, Finsupp.update_apply, h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  {a : Fin j}

lemma norm_sum_le_sup {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma rootSet_zero_self : artinSchreier p a (0 : P) a = X a ^ p := by
  rw [aeval_self, zero_pow (by have := hp.out.two_le; omega), map_zero, zero_mul, sub_zero]

lemma rootSet_zero_pow (s : Fin j) (n : ℕ) :
    artinSchreier p a (0 : P) s ^ n = MvPowerSeries.monomial (scalar p a (Finsupp.single s n)) 1 := by
  classical
  by_cases h : s = a
  · subst h; rw [rootSet_zero_self, ← pow_mul, X_pow_eq]
    have e : scalar p s (Finsupp.single s n) = Finsupp.single s (p * n) := by
      ext t; by_cases ht : t = s
      · subst ht; simp [scale_self]
      · simp [scale_ne ht, Ne.symm ht]
    rw [e]
  · rw [aeval_ne_zero p 0 h, X_pow_eq]
    have e : scalar p a (Finsupp.single s n) = Finsupp.single s n := by
      ext t; by_cases ht : t = a
      · subst ht; simp [scale_self, h]
      · simp [scale_ne ht]
    rw [e]

lemma prod_rootSet_zero (d : Fin j →₀ ℕ) :
    (d.prod fun s e => artinSchreier p a (0 : P) s ^ e) = MvPowerSeries.monomial (scalar p a d) 1 := by
  refine Finsupp.induction d ?_ ?_
  · simp [scale_zero, monomial_zero_one]
  · intro s n d _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s e => artinSchreier p a (0 : P) s ^ e) (pow_zero _), ih,
      rootSet_zero_pow, scale_add, monomial_mul_monomial, mul_one]

lemma rootSet_zero_isAdmissible : ∀ m, constantCoeff (artinSchreier p a (0 : P) m) = 0 := by
  intro m; by_cases h : m = a
  · subst h; rw [rootSet_zero_self, map_pow, constantCoeff_X, zero_pow hp.out.ne_zero]
  · rw [aeval_ne_zero p 0 h, constantCoeff_X]

lemma isAdmissible_rootSet_zero : IsAdmissible 0 (artinSchreier p a (0 : P)) := isAdmissible_aeval p hp.out.one_lt.le a (by simp)

lemma coeff_compose_rootSet_zero_scale (g : series j P) (d : Fin j →₀ ℕ) :
    coeff (scalar p a d) (comparison (artinSchreier p a 0) g) = coeff d g := by
  classical
  rw [comp_eq_subst rootSet_zero_isAdmissible, coeff_subst (hasSubst_of_constantCoeff_zero rootSet_zero_isAdmissible)]
  simp_rw [prod_rootSet_zero, coeff_monomial]
  rw [finsum_eq_single _ d]
  · simp
  · intro d' hd'; rw [if_neg]; · simp
    intro h; exact hd' (scale_injective hp.out.pos h).symm

lemma coeff_compose_rootSet_zero_of (g : series j P) (L : Fin j →₀ ℕ) (h : ∀ d, scalar p a d ≠ L) :
    coeff L (comparison (artinSchreier p a 0) g) = 0 := by
  classical
  rw [comp_eq_subst rootSet_zero_isAdmissible, coeff_subst (hasSubst_of_constantCoeff_zero rootSet_zero_isAdmissible)]
  simp_rw [prod_rootSet_zero, coeff_monomial]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (Ne.symm (h d))]; simp

lemma coeff_term_embedding (g : series j P) (m : ℕ) (J : Fin j →₀ ℕ) :
    coeff (embedding p a m J) (comparison (artinSchreier p a 0) g * X a ^ m) = coeff J g := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, if_pos (single_le_embedding m J), embedding_sub, coeff_compose_rootSet_zero_scale,
    mul_one]

lemma coeff_term_of (g : series j P) (m : ℕ) (K : Fin j →₀ ℕ) (h : ∀ J, K ≠ embedding p a m J) :
    coeff K (comparison (artinSchreier p a 0) g * X a ^ m) = 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial]
  split_ifs with hK
  · rw [coeff_compose_rootSet_zero_of g _ (fun d hd => h d (eq_embedding_of_sub hK hd.symm)), zero_mul]
  · rfl

variable (p a) in
noncomputable def term (τ : Fin j → series j P) (G : Fin p → series j P) : series j P :=
  ∑ m : Fin p, comparison τ (G m) * X a ^ (m : ℕ)

variable (p a) in
noncomputable def baseGroup (f : series j P) (m : Fin p) : series j P := fun J => coeff (embedding p a m J) f

lemma coeff_baseGroup (f : series j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff J (baseGroup p a f m) = coeff (embedding p a m J) f := rfl

lemma coeff_termSeries_zero_embedding (G : Fin p → series j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff (embedding p a m J) (term p a (artinSchreier p a 0) G) = coeff J (G m) := by
  rw [term, map_sum, Finset.sum_eq_single m]
  · exact coeff_term_embedding _ _ _
  · intro m' _ hm'
    exact coeff_term_of _ _ _ fun J' h => hm' (Fin.ext (embedding_injective hp.out.pos m.2 m'.2 h).1.symm)
  · simp

lemma baseSeries_termSeries_zero (G : Fin p → series j P) (m : Fin p) : baseGroup p a (term p a (artinSchreier p a 0) G) m = G m := by
  ext J; rw [coeff_baseGroup, coeff_termSeries_zero_embedding]

lemma termSeries_zero_baseSeries (f : series j P) : term p a (artinSchreier p a 0) (baseGroup p a f) = f := by
  ext K
  have hm : K a % p < p := Nat.mod_lt _ hp.out.pos
  have := coeff_termSeries_zero_embedding (a := a) (baseGroup p a f) ⟨K a % p, hm⟩ (decomposition p a K)
  have e : embedding p a ((⟨K a % p, hm⟩ : Fin p) : ℕ) (decomposition p a K) = K := embedding_decreasing K
  rw [e] at this
  rw [this, coeff_baseGroup, e]

lemma hasBoundedCoeffs_baseSeries {f : series j P} (hf : IsBounded f) (m : Fin p) : IsBounded (baseGroup p a f m) :=
  ⟨supNorm f, fun J => by rw [coeff_baseGroup]; exact norm_coeff_le_supNorm hf _⟩

lemma supNorm_baseSeries_le {f : series j P} (hf : IsBounded f) (m : Fin p) : supNorm (baseGroup p a f m) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg f) fun J => by rw [coeff_baseGroup]; exact norm_coeff_le_supNorm hf _

lemma hasBoundedCoeffs_termSeries {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {G : Fin p → series j P}
    (hG : ∀ m, IsBounded (G m)) :
    IsBounded (term p a τ G) :=
  hasBoundedCoeffs_sum _ _ fun m _ =>
    hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _)

lemma supNorm_termSeries_le {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {G : Fin p → series j P}
    (hG : ∀ m, IsBounded (G m))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m, supNorm (G m) ≤ M) : supNorm (term p a τ G) ≤ M := by
  classical
  refine supNorm_le hM0 fun K => ?_
  rw [term, map_sum]
  refine norm_sum_le_sup _ _ hM0 fun m _ => ?_
  have h1 : ∀ I, ‖coeff I (comparison τ (G m))‖ ≤ M := fun I =>
    (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) I).trans
      ((supNorm_comp_le hτ le_rfl zero_le_one (hG m)).trans (hM m))
  simpa using norm_coeff_mul_le hM0 zero_le_one h1 (isIntegral_pow (isIntegral_X a) _) K

lemma supNorm_le_termSeries_zero {G : Fin p → series j P} (hG : ∀ m, IsBounded (G m)) (m : Fin p) :
    supNorm (G m) ≤ supNorm (term p a (artinSchreier p a 0) G) := by
  conv_lhs => rw [← baseSeries_termSeries_zero (a := a) G m]
  exact supNorm_baseSeries_le (hasBoundedCoeffs_termSeries isAdmissible_rootSet_zero hG) m

lemma closure_rootSet {π : P} (m : Fin j) :
    closure (‖π‖ ^ (p - 1)) (artinSchreier p a π m) (artinSchreier p a 0 m) := by
  classical
  intro I
  by_cases h : m = a
  · subst h
    rw [aeval_self, rootSet_zero_self, sub_sub_cancel_left, map_neg, norm_neg, coeff_C_mul, norm_mul,
      norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (isIntegral_X m I)
  · rw [aeval_ne_zero p π h, aeval_ne_zero p 0 h, sub_self, map_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) _

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
