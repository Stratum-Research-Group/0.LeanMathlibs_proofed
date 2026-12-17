import Desingularization.SemistableReduction.TaylorPolydiscs.CoefficientCloseness
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower

section
variable {j : ℕ} (p : ℕ) (a : Fin j)

noncomputable def exponentMulAdd (m : ℕ) (J : Fin j →₀ ℕ) : Fin j →₀ ℕ := J.update a (p * J a + m)

noncomputable def exponentScaled (d : Fin j →₀ ℕ) : Fin j →₀ ℕ := d.update a (p * d a)

variable {p a}

lemma exponentMulAdd_apply_self (m : ℕ) (J : Fin j →₀ ℕ) : exponentMulAdd p a m J a = p * J a + m := by
  classical simp [exponentMulAdd, Finsupp.update_apply]

lemma exponentMulAdd_apply_of_ne {m : ℕ} {J : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : exponentMulAdd p a m J s = J s := by
  classical simp [exponentMulAdd, Finsupp.update_apply, h]

lemma exponentScaled_apply_self (d : Fin j →₀ ℕ) : exponentScaled p a d a = p * d a := by
  classical simp [exponentScaled, Finsupp.update_apply]

lemma exponentScaled_apply_of_ne {d : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : exponentScaled p a d s = d s := by
  classical simp [exponentScaled, Finsupp.update_apply, h]

lemma exponentScaled_zero : exponentScaled p a (0 : Fin j →₀ ℕ) = 0 := by
  ext s; by_cases h : s = a
  · subst h; simp [exponentScaled_apply_self]
  · simp [exponentScaled_apply_of_ne h]

lemma exponentScaled_add (d e : Fin j →₀ ℕ) : exponentScaled p a (d + e) = exponentScaled p a d + exponentScaled p a e := by
  ext s; by_cases h : s = a
  · subst h; simp only [exponentScaled_apply_self, Finsupp.add_apply]; ring
  · simp [exponentScaled_apply_of_ne h]

lemma exponentScaled_injective (hp : 0 < p) {d e : Fin j →₀ ℕ} (h : exponentScaled p a d = exponentScaled p a e) : d = e := by
  ext s; by_cases hs : s = a
  · subst hs; have := congrArg (fun f => f s) h; simp only [exponentScaled_apply_self] at this
    exact Nat.eq_of_mul_eq_mul_left hp this
  · have := congrArg (fun f => f s) h; simpa [exponentScaled_apply_of_ne hs] using this

lemma exponentMulAdd_sub_single (m : ℕ) (J : Fin j →₀ ℕ) : exponentMulAdd p a m J - Finsupp.single a m = exponentScaled p a J := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [exponentMulAdd_apply_self, exponentScaled_apply_self]
  · simp [exponentMulAdd_apply_of_ne h, exponentScaled_apply_of_ne h, Ne.symm h]

lemma single_le_exponentMulAdd (m : ℕ) (J : Fin j →₀ ℕ) : Finsupp.single a m ≤ exponentMulAdd p a m J := by
  classical
  intro s; by_cases h : s = a
  · subst h; simp [exponentMulAdd_apply_self]
  · simp [Ne.symm h]

lemma eq_exponentMulAdd_of_sub_single {m : ℕ} {K d : Fin j →₀ ℕ} (hK : Finsupp.single a m ≤ K)
    (h : K - Finsupp.single a m = exponentScaled p a d) : K = exponentMulAdd p a m d := by
  classical
  ext s; have := congrArg (fun f => f s) h; have hs := hK s
  by_cases hsa : s = a
  · subst hsa; simp [exponentScaled_apply_self, exponentMulAdd_apply_self] at this hs ⊢; omega
  · simpa [exponentMulAdd_apply_of_ne hsa, exponentScaled_apply_of_ne hsa, Finsupp.single_apply, Ne.symm hsa] using this

lemma exponentMulAdd_inj (hp : 0 < p) {m m' : ℕ} (hm : m < p) (hm' : m' < p) {J J' : Fin j →₀ ℕ}
    (h : exponentMulAdd p a m J = exponentMulAdd p a m' J') : m = m' ∧ J = J' := by
  have ha := congrArg (fun f => f a) h
  simp only [exponentMulAdd_apply_self] at ha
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
  · have := congrArg (fun f => f s) h; simpa [exponentMulAdd_apply_of_ne hs] using this

noncomputable def exponentDiv (p : ℕ) (a : Fin j) (K : Fin j →₀ ℕ) : Fin j →₀ ℕ := K.update a (K a / p)

lemma exponentMulAdd_exponentDiv (K : Fin j →₀ ℕ) : exponentMulAdd p a (K a % p) (exponentDiv p a K) = K := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [exponentMulAdd_apply_self, exponentDiv, Finsupp.update_apply, Nat.div_add_mod]
  · simp [exponentMulAdd_apply_of_ne h, exponentDiv, Finsupp.update_apply, h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  {a : Fin j}

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C)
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
    artinSchreierSubst p a (0 : P) s ^ n = monomial (exponentScaled p a (Finsupp.single s n)) 1 := by
  classical
  by_cases h : s = a
  · subst h; rw [artinSchreierSubst_zero_self, ← pow_mul, X_pow_eq]
    have e : exponentScaled p s (Finsupp.single s n) = Finsupp.single s (p * n) := by
      ext t; by_cases ht : t = s
      · subst ht; simp [exponentScaled_apply_self]
      · simp [exponentScaled_apply_of_ne ht, Ne.symm ht]
    rw [e]
  · rw [artinSchreierSubst_of_ne p 0 h, X_pow_eq]
    have e : exponentScaled p a (Finsupp.single s n) = Finsupp.single s n := by
      ext t; by_cases ht : t = a
      · subst ht; simp [exponentScaled_apply_self, h]
      · simp [exponentScaled_apply_of_ne ht]
    rw [e]

lemma prod_artinSchreierSubst_zero_pow (d : Fin j →₀ ℕ) :
    (d.prod fun s e => artinSchreierSubst p a (0 : P) s ^ e) = monomial (exponentScaled p a d) 1 := by
  refine Finsupp.induction d ?_ ?_
  · simp [exponentScaled_zero, monomial_zero_one]
  · intro s n d _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s e => artinSchreierSubst p a (0 : P) s ^ e) (pow_zero _), ih,
      artinSchreierSubst_zero_pow, exponentScaled_add, monomial_mul_monomial, mul_one]

lemma constantCoeff_artinSchreierSubst_zero : ∀ m, constantCoeff (artinSchreierSubst p a (0 : P) m) = 0 := by
  intro m; by_cases h : m = a
  · subst h; rw [artinSchreierSubst_zero_self, map_pow, constantCoeff_X, zero_pow hp.out.ne_zero]
  · rw [artinSchreierSubst_of_ne p 0 h, constantCoeff_X]

lemma isAdmissible_artinSchreierSubst_zero : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a (0 : P)) := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a (by simp)

lemma coeff_exponentScaled_comp_artinSchreierSubst_zero (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (exponentScaled p a d) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g) = coeff d g := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst constantCoeff_artinSchreierSubst_zero, coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_artinSchreierSubst_zero)]
  simp_rw [prod_artinSchreierSubst_zero_pow, coeff_monomial]
  rw [finsum_eq_single _ d]
  · simp
  · intro d' hd'; rw [if_neg]; · simp
    intro h; exact hd' (exponentScaled_injective hp.out.pos h).symm

lemma coeff_comp_artinSchreierSubst_zero_of_ne (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (L : Fin j →₀ ℕ) (h : ∀ d, exponentScaled p a d ≠ L) :
    coeff L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g) = 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst constantCoeff_artinSchreierSubst_zero, coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_artinSchreierSubst_zero)]
  simp_rw [prod_artinSchreierSubst_zero_pow, coeff_monomial]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (Ne.symm (h d))]; simp

lemma coeff_exponentMulAdd_comp_mul_X_pow (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (J : Fin j →₀ ℕ) :
    coeff (exponentMulAdd p a m J) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g * X a ^ m) = coeff J g := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, if_pos (single_le_exponentMulAdd m J), exponentMulAdd_sub_single, coeff_exponentScaled_comp_artinSchreierSubst_zero,
    mul_one]

lemma coeff_comp_mul_X_pow_of_ne (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (K : Fin j →₀ ℕ) (h : ∀ J, K ≠ exponentMulAdd p a m J) :
    coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g * X a ^ m) = 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial]
  split_ifs with hK
  · rw [coeff_comp_artinSchreierSubst_zero_of_ne g _ (fun d hd => h d (eq_exponentMulAdd_of_sub_single hK hd.symm)), zero_mul]
  · rfl

variable (p a) in
noncomputable def assembleComponents (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ∑ m : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m) * X a ^ (m : ℕ)

variable (p a) in
noncomputable def decompositionComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun J => coeff (exponentMulAdd p a m J) f

lemma coeff_decompositionComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff J (decompositionComponent p a f m) = coeff (exponentMulAdd p a m J) f := rfl

lemma coeff_exponentMulAdd_assembleComponents (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff (exponentMulAdd p a m J) (assembleComponents p a (artinSchreierSubst p a 0) G) = coeff J (G m) := by
  rw [assembleComponents, map_sum, Finset.sum_eq_single m]
  · exact coeff_exponentMulAdd_comp_mul_X_pow _ _ _
  · intro m' _ hm'
    exact coeff_comp_mul_X_pow_of_ne _ _ _ fun J' h => hm' (Fin.ext (exponentMulAdd_inj hp.out.pos m.2 m'.2 h).1.symm)
  · simp

lemma decompositionComponent_assembleComponents (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) : decompositionComponent p a (assembleComponents p a (artinSchreierSubst p a 0) G) m = G m := by
  ext J; rw [coeff_decompositionComponent, coeff_exponentMulAdd_assembleComponents]

lemma assembleComponents_decompositionComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : assembleComponents p a (artinSchreierSubst p a 0) (decompositionComponent p a f) = f := by
  ext K
  have hm : K a % p < p := Nat.mod_lt _ hp.out.pos
  have := coeff_exponentMulAdd_assembleComponents (a := a) (decompositionComponent p a f) ⟨K a % p, hm⟩ (exponentDiv p a K)
  have e : exponentMulAdd p a ((⟨K a % p, hm⟩ : Fin p) : ℕ) (exponentDiv p a K) = K := exponentMulAdd_exponentDiv K
  rw [e] at this
  rw [this, coeff_decompositionComponent, e]

lemma isBounded_decompositionComponent {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (decompositionComponent p a f m) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun J => by rw [coeff_decompositionComponent]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _⟩

lemma supNorm_decompositionComponent_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.supNorm (decompositionComponent p a f m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun J => by rw [coeff_decompositionComponent]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _

lemma isBounded_assembleComponents {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (assembleComponents p a τ G) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun m _ =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _)

lemma supNorm_assembleComponents_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ M) : Desingularization.NonarchimedeanAnalysis.supNorm (assembleComponents p a τ G) ≤ M := by
  classical
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hM0 fun K => ?_
  rw [assembleComponents, map_sum]
  refine norm_sum_le_of_forall_le _ _ hM0 fun m _ => ?_
  have h1 : ∀ I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m))‖ ≤ M := fun I =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) I).trans
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτ le_rfl zero_le_one (hG m)).trans (hM m))
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hM0 zero_le_one h1 (isIntegral_pow (isIntegral_X a) _) K

lemma supNorm_le_supNorm_assembleComponents_zero {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) (m : Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (assembleComponents p a (artinSchreierSubst p a 0) G) := by
  conv_lhs => rw [← decompositionComponent_assembleComponents (a := a) G m]
  exact supNorm_decompositionComponent_le (isBounded_assembleComponents isAdmissible_artinSchreierSubst_zero hG) m

lemma isCoeffClose_artinSchreierSubst_zero {π : P} (m : Fin j) :
    IsCoeffClose (‖π‖ ^ (p - 1)) (artinSchreierSubst p a π m) (artinSchreierSubst p a 0 m) := by
  classical
  intro I
  by_cases h : m = a
  · subst h
    rw [artinSchreierSubst_self, artinSchreierSubst_zero_self, sub_sub_cancel_left, map_neg, norm_neg, coeff_C_mul, norm_mul,
      norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (isIntegral_X m I)
  · rw [artinSchreierSubst_of_ne p π h, artinSchreierSubst_of_ne p 0 h, sub_self, map_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) _

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower
