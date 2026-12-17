import Desingularization.SemistableReduction.PthRootSeries.WeightedCoeffBound

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {P : Type u} [NormedField P]

def OrderAtLeast (k : ℕ) (f : PowerSeries P) : Prop := ∀ n, n < k → PowerSeries.coeff n f = 0

lemma orderAtLeast_zero (f : PowerSeries P) : OrderAtLeast 0 f := fun _ hn => absurd hn (Nat.not_lt_zero _)

lemma OrderAtLeast.mono {k k' : ℕ} {f : PowerSeries P} (h : OrderAtLeast k f) (hk : k' ≤ k) : OrderAtLeast k' f :=
  fun n hn => h n (lt_of_lt_of_le hn hk)

lemma orderAtLeast_add {k : ℕ} {f g : PowerSeries P} (hf : OrderAtLeast k f) (hg : OrderAtLeast k g) : OrderAtLeast k (f + g) :=
  fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]

lemma orderAtLeast_neg {k : ℕ} {f : PowerSeries P} (hf : OrderAtLeast k f) : OrderAtLeast k (-f) :=
  fun n hn => by rw [map_neg, hf n hn, neg_zero]

lemma orderAtLeast_sub {k : ℕ} {f g : PowerSeries P} (hf : OrderAtLeast k f) (hg : OrderAtLeast k g) : OrderAtLeast k (f - g) := by
  rw [sub_eq_add_neg]; exact orderAtLeast_add hf (orderAtLeast_neg hg)

lemma orderAtLeast_mul {a b : ℕ} {f g : PowerSeries P} (hf : OrderAtLeast a f) (hg : OrderAtLeast b g) : OrderAtLeast (a + b) (f * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma orderAtLeast_sum {ι : Type*} (s : Finset ι) {k : ℕ} (f : ι → PowerSeries P) (h : ∀ i ∈ s, OrderAtLeast k (f i)) :
    OrderAtLeast k (∑ i ∈ s, f i) := fun n hn => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

lemma orderAtLeast_pow {a : ℕ} {f : PowerSeries P} (hf : OrderAtLeast a f) (k : ℕ) : OrderAtLeast (a * k) (f ^ k) := by
  induction k with
  | zero => exact orderAtLeast_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact orderAtLeast_mul ih hf

lemma orderAtLeast_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ) (f : ι → PowerSeries P)
    (h : ∀ i ∈ s, OrderAtLeast (a i) (f i)) : OrderAtLeast (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact orderAtLeast_zero _
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact orderAtLeast_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma orderAtLeast_one_iff {f : PowerSeries P} : OrderAtLeast 1 f ↔ PowerSeries.constantCoeff f = 0 := by
  constructor
  · intro h; simpa using h 0 one_pos
  · intro h n hn; rw [Nat.lt_one_iff.1 hn]; simpa using h

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P]

noncomputable def monomialOfFamily (X : σ → PowerSeries P) (I : σ →₀ ℕ) : PowerSeries P := I.prod fun s e => X s ^ e

lemma monomialOfFamily_eq_prod_pow (X : σ → PowerSeries P) (I : σ →₀ ℕ) : monomialOfFamily X I = ∏ s ∈ I.support, X s ^ I s := rfl

lemma monomialOfFamily_zero (X : σ → PowerSeries P) : monomialOfFamily X 0 = 1 := by simp [monomialOfFamily]

lemma monomialOfFamily_add (X : σ → PowerSeries P) (I J : σ →₀ ℕ) : monomialOfFamily X (I + J) = monomialOfFamily X I * monomialOfFamily X J :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monomialOfFamily_single (X : σ → PowerSeries P) (s : σ) (k : ℕ) : monomialOfFamily X (Finsupp.single s k) = X s ^ k := by
  simp [monomialOfFamily, Finsupp.prod_single_index]

lemma finite_setOf_degree_le (d : ℕ) : {I : σ →₀ ℕ | I.degree ≤ d}.Finite := by
  apply (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => d)).subset
  intro I hI
  rw [Set.mem_Iic, Finsupp.le_def]; intro m
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (Finsupp.le_degree m I).trans (by simpa using hI)

noncomputable def multiIndicesDegreeLe (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) : Finset (σ →₀ ℕ) := (finite_setOf_degree_le (σ := σ) d).toFinset

lemma mem_multiIndicesDegreeLe {d : ℕ} {I : σ →₀ ℕ} : I ∈ multiIndicesDegreeLe σ d ↔ I.degree ≤ d := by simp [multiIndicesDegreeLe]

def ConstantCoeffsZero (X : σ → PowerSeries P) : Prop := ∀ s, PowerSeries.constantCoeff (X s) = 0

lemma ConstantCoeffsZero.hasSubst {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) : HasSubst X :=
  hasSubst_of_constantCoeff_zero fun s => h s

lemma orderAtLeast_monomialOfFamily {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) (I : σ →₀ ℕ) : OrderAtLeast I.degree (monomialOfFamily X I) := by
  rw [monomialOfFamily_eq_prod_pow, Finsupp.degree]
  apply orderAtLeast_prod
  intro s _
  simpa using orderAtLeast_pow (orderAtLeast_one_iff.2 (h s)) (I s)

lemma coeff_monomialOfFamily_eq_zero_of_lt_degree {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) {I : σ →₀ ℕ} {d : ℕ} (hd : d < I.degree) :
    PowerSeries.coeff d (monomialOfFamily X I) = 0 := orderAtLeast_monomialOfFamily h I d hd

lemma coeff_subst_eq_sum_coeff_mul {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) (G : MvPowerSeries σ P) (d : ℕ)
    (s : Finset (σ →₀ ℕ)) (hs : multiIndicesDegreeLe σ d ⊆ s) :
    PowerSeries.coeff d (subst X G) = ∑ I ∈ s, coeff I G * PowerSeries.coeff d (monomialOfFamily X I) := by
  have e := coeff_subst h.hasSubst G (Finsupp.single () d)
  change PowerSeries.coeff d (subst X G) = _ at e
  rw [e, finsum_eq_sum_of_support_subset _ (s := s)]
  · rfl
  · intro I hI
    rw [Function.mem_support] at hI
    apply hs; rw [mem_multiIndicesDegreeLe]
    by_contra hlt
    exact hI (by
      change coeff I G • PowerSeries.coeff d (monomialOfFamily X I) = 0
      rw [coeff_monomialOfFamily_eq_zero_of_lt_degree h (not_le.1 hlt), smul_zero])

lemma coeff_subst_eq_coeff_sum {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) (G : MvPowerSeries σ P) (d : ℕ)
    (s : Finset (σ →₀ ℕ)) (hs : multiIndicesDegreeLe σ d ⊆ s) :
    PowerSeries.coeff d (subst X G) =
      PowerSeries.coeff d (∑ I ∈ s, PowerSeries.C (coeff I G) * monomialOfFamily X I) := by
  rw [coeff_subst_eq_sum_coeff_mul h G d s hs, map_sum]
  simp [PowerSeries.coeff_C_mul]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma weightedCoeffBound_monomialOfFamily {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) {X : σ → PowerSeries P} (hX : ∀ s, WeightedCoeffBound r (X s) θ)
    (I : σ →₀ ℕ) : WeightedCoeffBound r (monomialOfFamily X I) (θ ^ I.degree) := by
  have hd : θ ^ I.degree = ∏ s ∈ I.support, θ ^ I s := by rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [monomialOfFamily_eq_prod_pow, hd]
  exact weightedCoeffBound_prod _ hr _ (fun _ => pow_nonneg hθ _) _ fun s _ => weightedCoeffBound_pow hr hθ (hX s) _

lemma weightedCoeffBound_subst {r θ B : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hB : 0 ≤ B) {X : σ → PowerSeries P} (h0 : ConstantCoeffsZero X)
    (hX : ∀ s, WeightedCoeffBound r (X s) θ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ * θ ^ I.degree ≤ B) :
    WeightedCoeffBound r (subst X G) B := by
  intro d
  rw [coeff_subst_eq_coeff_sum h0 G d (multiIndicesDegreeLe σ d) subset_rfl]
  refine weightedCoeffBound_sum _ hr.le hB _ (fun I _ => ?_) d
  have := weightedCoeffBound_mul hr (norm_nonneg _) (pow_nonneg hθ _) (weightedCoeffBound_C (r := r) (coeff I G)) (weightedCoeffBound_monomialOfFamily hr hθ hX I)
  exact this.mono (hG I)

lemma weightedCoeffBound_prod_sub {ι : Type*} (S : Finset ι) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (a b : ι → PowerSeries P) (ha : ∀ i ∈ S, WeightedCoeffBound r (a i) 1) (hb : ∀ i ∈ S, WeightedCoeffBound r (b i) 1)
    (hab : ∀ i ∈ S, WeightedCoeffBound r (a i - b i) δ) : WeightedCoeffBound r (∏ i ∈ S, a i - ∏ i ∈ S, b i) δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using weightedCoeffBound_zero r hδ
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a x * ∏ i ∈ S, a i - b x * ∏ i ∈ S, b i =
        a x * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a x - b x) * ∏ i ∈ S, b i := by ring
    rw [e]
    have hpb : WeightedCoeffBound r (∏ i ∈ S, b i) 1 := by
      simpa using weightedCoeffBound_prod S hr (fun _ => (1 : ℝ)) (fun _ => zero_le_one) b
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have h1 := weightedCoeffBound_mul hr zero_le_one hδ (ha x (Finset.mem_insert_self _ _))
      (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        (fun i hi => hab i (Finset.mem_insert_of_mem hi)))
    have h2 := weightedCoeffBound_mul hr hδ zero_le_one (hab x (Finset.mem_insert_self _ _)) hpb
    rw [one_mul] at h1; rw [mul_one] at h2
    exact weightedCoeffBound_add h1 h2 hr.le

lemma orderAtLeast_prod_sub {ι : Type*} (S : Finset ι) {k : ℕ} (a b : ι → PowerSeries P)
    (hab : ∀ i ∈ S, OrderAtLeast k (a i - b i)) : OrderAtLeast k (∏ i ∈ S, a i - ∏ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; intro n _; simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a x * ∏ i ∈ S, a i - b x * ∏ i ∈ S, b i =
        a x * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a x - b x) * ∏ i ∈ S, b i := by ring
    rw [e]
    have h1 := orderAtLeast_mul (orderAtLeast_zero (a x)) (ih fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have h2 := orderAtLeast_mul (hab x (Finset.mem_insert_self _ _)) (orderAtLeast_zero (∏ i ∈ S, b i))
    rw [zero_add] at h1; rw [add_zero] at h2
    exact orderAtLeast_add h1 h2

lemma monomialOfFamily_eq_prod_prod (X : σ → PowerSeries P) (I : σ →₀ ℕ) :
    monomialOfFamily X I = ∏ s ∈ I.support, ∏ _j ∈ Finset.range (I s), X s := by
  rw [monomialOfFamily_eq_prod_pow]; simp [Finset.prod_const]

lemma weightedCoeffBound_monomialOfFamily_sub {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) {X Y : σ → PowerSeries P} (hX : ∀ s, WeightedCoeffBound r (X s) 1)
    (hY : ∀ s, WeightedCoeffBound r (Y s) 1) (hXY : ∀ s, WeightedCoeffBound r (X s - Y s) δ) (I : σ →₀ ℕ) :
    WeightedCoeffBound r (monomialOfFamily X I - monomialOfFamily Y I) δ := by
  rw [monomialOfFamily_eq_prod_prod, monomialOfFamily_eq_prod_prod]
  have hp : ∀ (Z : σ → PowerSeries P), (∀ s, WeightedCoeffBound r (Z s) 1) → ∀ s, WeightedCoeffBound r (∏ _j ∈ Finset.range (I s), Z s) 1 :=
    fun Z hZ s => by
      have := weightedCoeffBound_prod (Finset.range (I s)) hr (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => Z s) (fun _ _ => hZ s)
      simpa using this
  exact weightedCoeffBound_prod_sub _ hr hδ _ _ (fun s _ => hp X hX s) (fun s _ => hp Y hY s) fun s _ =>
    weightedCoeffBound_prod_sub _ hr hδ _ _ (fun _ _ => hX s) (fun _ _ => hY s) fun _ _ => hXY s

lemma orderAtLeast_monomialOfFamily_sub {k : ℕ} {X Y : σ → PowerSeries P} (hXY : ∀ s, OrderAtLeast k (X s - Y s)) (I : σ →₀ ℕ) :
    OrderAtLeast k (monomialOfFamily X I - monomialOfFamily Y I) := by
  rw [monomialOfFamily_eq_prod_prod, monomialOfFamily_eq_prod_prod]
  exact orderAtLeast_prod_sub _ _ _ fun s _ => orderAtLeast_prod_sub _ _ _ fun _ _ => hXY s

lemma weightedCoeffBound_subst_sub {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hC : 0 ≤ C) {X Y : σ → PowerSeries P}
    (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y) (hX : ∀ s, WeightedCoeffBound r (X s) 1) (hY : ∀ s, WeightedCoeffBound r (Y s) 1)
    (hXY : ∀ s, WeightedCoeffBound r (X s - Y s) δ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ ≤ C) :
    WeightedCoeffBound r (subst X G - subst Y G) (C * δ) := by
  intro d
  rw [map_sub, coeff_subst_eq_coeff_sum hX0 G d (multiIndicesDegreeLe σ d) subset_rfl,
    coeff_subst_eq_coeff_sum hY0 G d (multiIndicesDegreeLe σ d) subset_rfl, ← map_sub, ← Finset.sum_sub_distrib]
  refine weightedCoeffBound_sum _ hr.le (mul_nonneg hC hδ) _ (fun I _ => ?_) d
  rw [← mul_sub]
  exact (weightedCoeffBound_mul hr (norm_nonneg _) hδ (weightedCoeffBound_C (r := r) (coeff I G)) (weightedCoeffBound_monomialOfFamily_sub hr hδ hX hY hXY I)).mono
    (mul_le_mul_of_nonneg_right (hG I) hδ)

lemma orderAtLeast_subst_sub {k : ℕ} {X Y : σ → PowerSeries P} (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y)
    (hXY : ∀ s, OrderAtLeast k (X s - Y s)) (G : MvPowerSeries σ P) : OrderAtLeast k (subst X G - subst Y G) := by
  intro d hd
  rw [map_sub, coeff_subst_eq_coeff_sum hX0 G d (multiIndicesDegreeLe σ d) subset_rfl,
    coeff_subst_eq_coeff_sum hY0 G d (multiIndicesDegreeLe σ d) subset_rfl, ← map_sub, ← Finset.sum_sub_distrib]
  refine orderAtLeast_sum _ _ (fun I _ => ?_) d hd
  rw [← mul_sub]
  simpa using orderAtLeast_mul (orderAtLeast_zero (PowerSeries.C (coeff I G))) (orderAtLeast_monomialOfFamily_sub hXY I)

lemma orderAtLeast_subst_of_coeff_eq_zero {k : ℕ} {X : σ → PowerSeries P} (hX0 : ConstantCoeffsZero X) {G : MvPowerSeries σ P}
    (hG : ∀ I : σ →₀ ℕ, I.degree < k → coeff I G = 0) : OrderAtLeast k (subst X G) := by
  intro d hd
  rw [coeff_subst_eq_sum_coeff_mul hX0 G d (multiIndicesDegreeLe σ d) subset_rfl]
  exact Finset.sum_eq_zero fun I hI => by
    rw [hG I (lt_of_le_of_lt (mem_multiIndicesDegreeLe.1 hI) hd), zero_mul]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffTendstoZero (f : PowerSeries P) : Prop := Tendsto (fun n => ‖PowerSeries.coeff n f‖) atTop (𝓝 0)

lemma coeffTendstoZero_iff_isRestricted (f : PowerSeries P) : CoeffTendstoZero f ↔ PowerSeries.IsRestricted 1 f := by
  rw [PowerSeries.isRestricted_iff']; simp [CoeffTendstoZero]

lemma coeffTendstoZero_mul {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) : CoeffTendstoZero (f * g) := by
  rw [coeffTendstoZero_iff_isRestricted] at *; exact PowerSeries.isRestricted.mul 1 hf hg

lemma coeffTendstoZero_add {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) : CoeffTendstoZero (f + g) := by
  rw [coeffTendstoZero_iff_isRestricted] at *; exact PowerSeries.isRestricted.add 1 hf hg

lemma coeffTendstoZero_neg {f : PowerSeries P} (hf : CoeffTendstoZero f) : CoeffTendstoZero (-f) := by
  rw [coeffTendstoZero_iff_isRestricted] at *; exact PowerSeries.isRestricted.neg 1 hf

lemma coeffTendstoZero_sub {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) : CoeffTendstoZero (f - g) := by
  rw [sub_eq_add_neg]; exact coeffTendstoZero_add hf (coeffTendstoZero_neg hg)

lemma coeffTendstoZero_C (c : P) : CoeffTendstoZero (PowerSeries.C c) := by rw [coeffTendstoZero_iff_isRestricted]; exact PowerSeries.isRestricted_C 1 c

lemma coeffTendstoZero_one : CoeffTendstoZero (1 : PowerSeries P) := by simpa using coeffTendstoZero_C (1 : P)

lemma coeffTendstoZero_X : CoeffTendstoZero (PowerSeries.X : PowerSeries P) := by
  have : (PowerSeries.X : PowerSeries P) = PowerSeries.monomial 1 1 := by
    ext n; simp [PowerSeries.coeff_X, PowerSeries.coeff_monomial]
  rw [coeffTendstoZero_iff_isRestricted, this]; exact PowerSeries.isRestricted_monomial 1 1 (1 : P)

lemma coeffTendstoZero_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries P) (h : ∀ i ∈ S, CoeffTendstoZero (f i)) :
    CoeffTendstoZero (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using coeffTendstoZero_one
  | insert x S hx ih =>
    rw [Finset.prod_insert hx]
    exact coeffTendstoZero_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffTendstoZero_coe (F : Polynomial P) : CoeffTendstoZero (F : PowerSeries P) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop F.natDegree] with n hn
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, norm_zero]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffTendstoZero_monomialOfFamily {X : σ → PowerSeries P} (hX : ∀ s, CoeffTendstoZero (X s)) (I : σ →₀ ℕ) : CoeffTendstoZero (monomialOfFamily X I) := by
  rw [monomialOfFamily_eq_prod_prod]; exact coeffTendstoZero_prod _ _ fun s _ => coeffTendstoZero_prod _ _ fun _ _ => hX s

lemma coeffTendstoZero_subst {θ C : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C) {X : σ → PowerSeries P} (h0 : ConstantCoeffsZero X)
    (hX : ∀ s, CoeffTendstoZero (X s)) (hXb : ∀ s, WeightedCoeffBound 1 (X s) θ) {G : MvPowerSeries σ P}
    (hG : ∀ I, ‖coeff I G‖ ≤ C) : CoeffTendstoZero (subst X G) := by
  rw [CoeffTendstoZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (C + 1)) by positivity) hθ1
  have hev : ∀ᶠ n in atTop, ∀ I ∈ multiIndicesDegreeLe σ K, ‖PowerSeries.coeff n (monomialOfFamily X I)‖ ≤ ε / (2 * (C + 1)) := by
    rw [Filter.eventually_all_finset]
    intro I _
    exact (coeffTendstoZero_monomialOfFamily hX I).eventually (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  rw [coeff_subst_eq_sum_coeff_mul h0 G n (multiIndicesDegreeLe σ n) subset_rfl]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity : 0 ≤ ε / 2)
    fun I _ => ?_) (half_lt_self hε)
  rw [norm_mul]
  have hCe : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases hI : I ∈ multiIndicesDegreeLe σ K
  · exact (mul_le_mul (hG I) (hN n hn I hI) (norm_nonneg _) hC).trans hCe
  · have hdeg : K < I.degree := by rw [mem_multiIndicesDegreeLe] at hI; omega
    have h1 := weightedCoeffBound_monomialOfFamily zero_lt_one hθ hXb I n
    rw [one_pow, mul_one] at h1
    refine (mul_le_mul (hG I) (h1.trans (pow_le_pow_of_le_one hθ hθ1.le hdeg.le)) (norm_nonneg _) hC).trans
      (le_trans (mul_le_mul_of_nonneg_left hK.le hC) hCe)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
