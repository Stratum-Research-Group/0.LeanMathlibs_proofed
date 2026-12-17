import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoefficientBound
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet

section
variable {P : Type u} [NormedField P]

def order (k : ℕ) (f : PowerSeries P) : Prop := ∀ n, n < k → PowerSeries.coeff n f = 0

lemma zero_le_order (f : PowerSeries P) : order 0 f := fun _ hn => absurd hn (Nat.not_lt_zero _)

lemma order.mono {k k' : ℕ} {f : PowerSeries P} (h : order k f) (hk : k' ≤ k) : order k' f :=
  fun n hn => h n (lt_of_lt_of_le hn hk)

lemma order_add {k : ℕ} {f g : PowerSeries P} (hf : order k f) (hg : order k g) : order k (f + g) :=
  fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]

lemma order_neg {k : ℕ} {f : PowerSeries P} (hf : order k f) : order k (-f) :=
  fun n hn => by rw [map_neg, hf n hn, neg_zero]

lemma order_sub {k : ℕ} {f g : PowerSeries P} (hf : order k f) (hg : order k g) : order k (f - g) := by
  rw [sub_eq_add_neg]; exact order_add hf (order_neg hg)

lemma order_mul {a b : ℕ} {f g : PowerSeries P} (hf : order a f) (hg : order b g) : order (a + b) (f * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma order_sum {ι : Type*} (s : Finset ι) {k : ℕ} (f : ι → PowerSeries P) (h : ∀ i ∈ s, order k (f i)) :
    order k (∑ i ∈ s, f i) := fun n hn => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

lemma order_pow {a : ℕ} {f : PowerSeries P} (hf : order a f) (k : ℕ) : order (a * k) (f ^ k) := by
  induction k with
  | zero => exact zero_le_order _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact order_mul ih hf

lemma order_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ) (f : ι → PowerSeries P)
    (h : ∀ i ∈ s, order (a i) (f i)) : order (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_le_order _
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact order_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma order_eq_one_iff {f : PowerSeries P} : order 1 f ↔ PowerSeries.constantCoeff f = 0 := by
  constructor
  · intro h; simpa using h 0 one_pos
  · intro h n hn; rw [Nat.lt_one_iff.1 hn]; simpa using h

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P]

noncomputable def minOrder (X : σ → PowerSeries P) (I : σ →₀ ℕ) : PowerSeries P := I.prod fun s e => X s ^ e

lemma monomial_eq (X : σ → PowerSeries P) (I : σ →₀ ℕ) : minOrder X I = ∏ s ∈ I.support, X s ^ I s := rfl

lemma monomial_zero (X : σ → PowerSeries P) : minOrder X 0 = 1 := by simp [minOrder]

lemma monomial_add (X : σ → PowerSeries P) (I J : σ →₀ ℕ) : minOrder X (I + J) = minOrder X I * minOrder X J :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monomial_single (X : σ → PowerSeries P) (s : σ) (k : ℕ) : minOrder X (Finsupp.single s k) = X s ^ k := by
  simp [minOrder, Finsupp.prod_single_index]

lemma finite_setOf_degree (d : ℕ) : {I : σ →₀ ℕ | I.degree ≤ d}.Finite := by
  apply (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => d)).subset
  intro I hI
  rw [Set.mem_Iic, Finsupp.le_def]; intro m
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (Finsupp.le_degree m I).trans (by simpa using hI)

noncomputable def substitution (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) : Finset (σ →₀ ℕ) := (finite_setOf_degree (σ := σ) d).toFinset

lemma mem_degreeSet {d : ℕ} {I : σ →₀ ℕ} : I ∈ substitution σ d ↔ I.degree ≤ d := by simp [substitution]

def zeroSet (X : σ → PowerSeries P) : Prop := ∀ s, PowerSeries.constantCoeff (X s) = 0

lemma zeroSet.hasSubst {X : σ → PowerSeries P} (h : zeroSet X) : HasSubst X :=
  hasSubst_of_constantCoeff_zero fun s => h s

lemma order_monomial {X : σ → PowerSeries P} (h : zeroSet X) (I : σ →₀ ℕ) : order I.degree (minOrder X I) := by
  rw [monomial_eq, Finsupp.degree]
  apply order_prod
  intro s _
  simpa using order_pow (order_eq_one_iff.2 (h s)) (I s)

lemma coeff_monomial_eq_zero {X : σ → PowerSeries P} (h : zeroSet X) {I : σ →₀ ℕ} {d : ℕ} (hd : d < I.degree) :
    PowerSeries.coeff d (minOrder X I) = 0 := order_monomial h I d hd

lemma coeff_subst_eq_finsum {X : σ → PowerSeries P} (h : zeroSet X) (G : MvPowerSeries σ P) (d : ℕ)
    (s : Finset (σ →₀ ℕ)) (hs : substitution σ d ⊆ s) :
    PowerSeries.coeff d (subst X G) = ∑ I ∈ s, coeff I G * PowerSeries.coeff d (minOrder X I) := by
  have e := coeff_subst h.hasSubst G (Finsupp.single () d)
  change PowerSeries.coeff d (subst X G) = _ at e
  rw [e, finsum_eq_sum_of_support_subset _ (s := s)]
  · rfl
  · intro I hI
    rw [Function.mem_support] at hI
    apply hs; rw [mem_degreeSet]
    by_contra hlt
    exact hI (by
      change coeff I G • PowerSeries.coeff d (minOrder X I) = 0
      rw [coeff_monomial_eq_zero h (not_le.1 hlt), smul_zero])

lemma coeff_subst_eq_sum {X : σ → PowerSeries P} (h : zeroSet X) (G : MvPowerSeries σ P) (d : ℕ)
    (s : Finset (σ →₀ ℕ)) (hs : substitution σ d ⊆ s) :
    PowerSeries.coeff d (subst X G) =
      PowerSeries.coeff d (∑ I ∈ s, PowerSeries.C (coeff I G) * minOrder X I) := by
  rw [coeff_subst_eq_finsum h G d s hs, map_sum]
  simp [PowerSeries.coeff_C_mul]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma bound_monomial {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) {X : σ → PowerSeries P} (hX : ∀ s, bound r (X s) θ)
    (I : σ →₀ ℕ) : bound r (minOrder X I) (θ ^ I.degree) := by
  have hd : θ ^ I.degree = ∏ s ∈ I.support, θ ^ I s := by rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [monomial_eq, hd]
  exact bound_prod _ hr _ (fun _ => pow_nonneg hθ _) _ fun s _ => bound_pow hr hθ (hX s) _

lemma bound_subst {r θ B : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hB : 0 ≤ B) {X : σ → PowerSeries P} (h0 : zeroSet X)
    (hX : ∀ s, bound r (X s) θ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ * θ ^ I.degree ≤ B) :
    bound r (subst X G) B := by
  intro d
  rw [coeff_subst_eq_sum h0 G d (substitution σ d) subset_rfl]
  refine bound_sum _ hr.le hB _ (fun I _ => ?_) d
  have := bound_mul hr (norm_nonneg _) (pow_nonneg hθ _) (bound_C (r := r) (coeff I G)) (bound_monomial hr hθ hX I)
  exact this.mono (hG I)

lemma bound_prod_sub {ι : Type*} (S : Finset ι) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (a b : ι → PowerSeries P) (ha : ∀ i ∈ S, bound r (a i) 1) (hb : ∀ i ∈ S, bound r (b i) 1)
    (hab : ∀ i ∈ S, bound r (a i - b i) δ) : bound r (∏ i ∈ S, a i - ∏ i ∈ S, b i) δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using bound_zero r hδ
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a x * ∏ i ∈ S, a i - b x * ∏ i ∈ S, b i =
        a x * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a x - b x) * ∏ i ∈ S, b i := by ring
    rw [e]
    have hpb : bound r (∏ i ∈ S, b i) 1 := by
      simpa using bound_prod S hr (fun _ => (1 : ℝ)) (fun _ => zero_le_one) b
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have h1 := bound_mul hr zero_le_one hδ (ha x (Finset.mem_insert_self _ _))
      (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        (fun i hi => hab i (Finset.mem_insert_of_mem hi)))
    have h2 := bound_mul hr hδ zero_le_one (hab x (Finset.mem_insert_self _ _)) hpb
    rw [one_mul] at h1; rw [mul_one] at h2
    exact bound_add h1 h2 hr.le

lemma order_prod_sub {ι : Type*} (S : Finset ι) {k : ℕ} (a b : ι → PowerSeries P)
    (hab : ∀ i ∈ S, order k (a i - b i)) : order k (∏ i ∈ S, a i - ∏ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; intro n _; simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a x * ∏ i ∈ S, a i - b x * ∏ i ∈ S, b i =
        a x * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a x - b x) * ∏ i ∈ S, b i := by ring
    rw [e]
    have h1 := order_mul (zero_le_order (a x)) (ih fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have h2 := order_mul (hab x (Finset.mem_insert_self _ _)) (zero_le_order (∏ i ∈ S, b i))
    rw [zero_add] at h1; rw [add_zero] at h2
    exact order_add h1 h2

lemma monomial_eq_prod_pow (X : σ → PowerSeries P) (I : σ →₀ ℕ) :
    minOrder X I = ∏ s ∈ I.support, ∏ _j ∈ Finset.range (I s), X s := by
  rw [monomial_eq]; simp [Finset.prod_const]

lemma bound_monomial_sub {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) {X Y : σ → PowerSeries P} (hX : ∀ s, bound r (X s) 1)
    (hY : ∀ s, bound r (Y s) 1) (hXY : ∀ s, bound r (X s - Y s) δ) (I : σ →₀ ℕ) :
    bound r (minOrder X I - minOrder Y I) δ := by
  rw [monomial_eq_prod_pow, monomial_eq_prod_pow]
  have hp : ∀ (Z : σ → PowerSeries P), (∀ s, bound r (Z s) 1) → ∀ s, bound r (∏ _j ∈ Finset.range (I s), Z s) 1 :=
    fun Z hZ s => by
      have := bound_prod (Finset.range (I s)) hr (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => Z s) (fun _ _ => hZ s)
      simpa using this
  exact bound_prod_sub _ hr hδ _ _ (fun s _ => hp X hX s) (fun s _ => hp Y hY s) fun s _ =>
    bound_prod_sub _ hr hδ _ _ (fun _ _ => hX s) (fun _ _ => hY s) fun _ _ => hXY s

lemma order_monomial_sub {k : ℕ} {X Y : σ → PowerSeries P} (hXY : ∀ s, order k (X s - Y s)) (I : σ →₀ ℕ) :
    order k (minOrder X I - minOrder Y I) := by
  rw [monomial_eq_prod_pow, monomial_eq_prod_pow]
  exact order_prod_sub _ _ _ fun s _ => order_prod_sub _ _ _ fun _ _ => hXY s

lemma bound_subst_sub {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hC : 0 ≤ C) {X Y : σ → PowerSeries P}
    (hX0 : zeroSet X) (hY0 : zeroSet Y) (hX : ∀ s, bound r (X s) 1) (hY : ∀ s, bound r (Y s) 1)
    (hXY : ∀ s, bound r (X s - Y s) δ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ ≤ C) :
    bound r (subst X G - subst Y G) (C * δ) := by
  intro d
  rw [map_sub, coeff_subst_eq_sum hX0 G d (substitution σ d) subset_rfl,
    coeff_subst_eq_sum hY0 G d (substitution σ d) subset_rfl, ← map_sub, ← Finset.sum_sub_distrib]
  refine bound_sum _ hr.le (mul_nonneg hC hδ) _ (fun I _ => ?_) d
  rw [← mul_sub]
  exact (bound_mul hr (norm_nonneg _) hδ (bound_C (r := r) (coeff I G)) (bound_monomial_sub hr hδ hX hY hXY I)).mono
    (mul_le_mul_of_nonneg_right (hG I) hδ)

lemma order_subst_sub {k : ℕ} {X Y : σ → PowerSeries P} (hX0 : zeroSet X) (hY0 : zeroSet Y)
    (hXY : ∀ s, order k (X s - Y s)) (G : MvPowerSeries σ P) : order k (subst X G - subst Y G) := by
  intro d hd
  rw [map_sub, coeff_subst_eq_sum hX0 G d (substitution σ d) subset_rfl,
    coeff_subst_eq_sum hY0 G d (substitution σ d) subset_rfl, ← map_sub, ← Finset.sum_sub_distrib]
  refine order_sum _ _ (fun I _ => ?_) d hd
  rw [← mul_sub]
  simpa using order_mul (zero_le_order (PowerSeries.C (coeff I G))) (order_monomial_sub hXY I)

lemma order_subst_of_order_le {k : ℕ} {X : σ → PowerSeries P} (hX0 : zeroSet X) {G : MvPowerSeries σ P}
    (hG : ∀ I : σ →₀ ℕ, I.degree < k → coeff I G = 0) : order k (subst X G) := by
  intro d hd
  rw [coeff_subst_eq_finsum hX0 G d (substitution σ d) subset_rfl]
  exact Finset.sum_eq_zero fun I hI => by
    rw [hG I (lt_of_le_of_lt (mem_degreeSet.1 hI) hd), zero_mul]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def restriction (f : PowerSeries P) : Prop := Tendsto (fun n => ‖PowerSeries.coeff n f‖) atTop (𝓝 0)

lemma isRestricted_iff (f : PowerSeries P) : restriction f ↔ PowerSeries.IsRestricted 1 f := by
  rw [PowerSeries.isRestricted_iff']; simp [restriction]

lemma isRestricted_mul {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) : restriction (f * g) := by
  rw [isRestricted_iff] at *; exact PowerSeries.isRestricted.mul 1 hf hg

lemma isRestricted_add {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) : restriction (f + g) := by
  rw [isRestricted_iff] at *; exact PowerSeries.isRestricted.add 1 hf hg

lemma isRestricted_neg {f : PowerSeries P} (hf : restriction f) : restriction (-f) := by
  rw [isRestricted_iff] at *; exact PowerSeries.isRestricted.neg 1 hf

lemma isRestricted_sub {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) : restriction (f - g) := by
  rw [sub_eq_add_neg]; exact isRestricted_add hf (isRestricted_neg hg)

lemma isRestricted_C (c : P) : restriction (PowerSeries.C c) := by rw [isRestricted_iff]; exact PowerSeries.isRestricted_C 1 c

lemma isRestricted_one : restriction (1 : PowerSeries P) := by simpa using isRestricted_C (1 : P)

lemma isRestricted_X : restriction (PowerSeries.X : PowerSeries P) := by
  have : (PowerSeries.X : PowerSeries P) = PowerSeries.monomial 1 1 := by
    ext n; simp [PowerSeries.coeff_X, PowerSeries.coeff_monomial]
  rw [isRestricted_iff, this]; exact PowerSeries.isRestricted_monomial 1 1 (1 : P)

lemma isRestricted_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries P) (h : ∀ i ∈ S, restriction (f i)) :
    restriction (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isRestricted_one
  | insert x S hx ih =>
    rw [Finset.prod_insert hx]
    exact isRestricted_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isRestricted_coe (F : Polynomial P) : restriction (F : PowerSeries P) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop F.natDegree] with n hn
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, norm_zero]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_monomial {X : σ → PowerSeries P} (hX : ∀ s, restriction (X s)) (I : σ →₀ ℕ) : restriction (minOrder X I) := by
  rw [monomial_eq_prod_pow]; exact isRestricted_prod _ _ fun s _ => isRestricted_prod _ _ fun _ _ => hX s

lemma isRestricted_subst {θ C : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C) {X : σ → PowerSeries P} (h0 : zeroSet X)
    (hX : ∀ s, restriction (X s)) (hXb : ∀ s, bound 1 (X s) θ) {G : MvPowerSeries σ P}
    (hG : ∀ I, ‖coeff I G‖ ≤ C) : restriction (subst X G) := by
  rw [restriction, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (C + 1)) by positivity) hθ1
  have hev : ∀ᶠ n in atTop, ∀ I ∈ substitution σ K, ‖PowerSeries.coeff n (minOrder X I)‖ ≤ ε / (2 * (C + 1)) := by
    rw [Filter.eventually_all_finset]
    intro I _
    exact (isRestricted_monomial hX I).eventually (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  rw [coeff_subst_eq_finsum h0 G n (substitution σ n) subset_rfl]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity : 0 ≤ ε / 2)
    fun I _ => ?_) (half_lt_self hε)
  rw [norm_mul]
  have hCe : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases hI : I ∈ substitution σ K
  · exact (mul_le_mul (hG I) (hN n hn I hI) (norm_nonneg _) hC).trans hCe
  · have hdeg : K < I.degree := by rw [mem_degreeSet] at hI; omega
    have h1 := bound_monomial zero_lt_one hθ hXb I n
    rw [one_pow, mul_one] at h1
    refine (mul_le_mul (hG I) (h1.trans (pow_le_pow_of_le_one hθ hθ1.le hdeg.le)) (norm_nonneg _) hC).trans
      (le_trans (mul_le_mul_of_nonneg_left hK.le hC) hCe)

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
