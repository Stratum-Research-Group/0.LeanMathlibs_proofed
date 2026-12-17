import Desingularization.LogResolution.ContractionFlows.WeightedCoeffBound
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

section
variable {P : Type u} [NormedField P]

def CoeffVanishBelow (k : ℕ) (f : PowerSeries P) : Prop := ∀ n, n < k → PowerSeries.coeff n f = 0

lemma coeffVanishBelow_zero (f : PowerSeries P) : CoeffVanishBelow 0 f := fun _ hn => absurd hn (Nat.not_lt_zero _)

lemma CoeffVanishBelow.mono {k k' : ℕ} {f : PowerSeries P} (h : CoeffVanishBelow k f) (hk : k' ≤ k) : CoeffVanishBelow k' f :=
  fun n hn => h n (lt_of_lt_of_le hn hk)

lemma coeffVanishBelow_add {k : ℕ} {f g : PowerSeries P} (hf : CoeffVanishBelow k f) (hg : CoeffVanishBelow k g) : CoeffVanishBelow k (f + g) :=
  fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]

lemma coeffVanishBelow_neg {k : ℕ} {f : PowerSeries P} (hf : CoeffVanishBelow k f) : CoeffVanishBelow k (-f) :=
  fun n hn => by rw [map_neg, hf n hn, neg_zero]

lemma coeffVanishBelow_sub {k : ℕ} {f g : PowerSeries P} (hf : CoeffVanishBelow k f) (hg : CoeffVanishBelow k g) : CoeffVanishBelow k (f - g) := by
  rw [sub_eq_add_neg]; exact coeffVanishBelow_add hf (coeffVanishBelow_neg hg)

lemma coeffVanishBelow_mul {a b : ℕ} {f g : PowerSeries P} (hf : CoeffVanishBelow a f) (hg : CoeffVanishBelow b g) : CoeffVanishBelow (a + b) (f * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma coeffVanishBelow_sum {ι : Type*} (s : Finset ι) {k : ℕ} (f : ι → PowerSeries P) (h : ∀ i ∈ s, CoeffVanishBelow k (f i)) :
    CoeffVanishBelow k (∑ i ∈ s, f i) := fun n hn => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

lemma coeffVanishBelow_pow {a : ℕ} {f : PowerSeries P} (hf : CoeffVanishBelow a f) (k : ℕ) : CoeffVanishBelow (a * k) (f ^ k) := by
  induction k with
  | zero => exact coeffVanishBelow_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact coeffVanishBelow_mul ih hf

lemma coeffVanishBelow_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ) (f : ι → PowerSeries P)
    (h : ∀ i ∈ s, CoeffVanishBelow (a i) (f i)) : CoeffVanishBelow (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact coeffVanishBelow_zero _
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact coeffVanishBelow_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffVanishBelow_one_iff {f : PowerSeries P} : CoeffVanishBelow 1 f ↔ PowerSeries.constantCoeff f = 0 := by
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

lemma coeffVanishBelow_degree_monomialOfFamily {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) (I : σ →₀ ℕ) : CoeffVanishBelow I.degree (monomialOfFamily X I) := by
  rw [monomialOfFamily_eq_prod_pow, Finsupp.degree]
  apply coeffVanishBelow_prod
  intro s _
  simpa using coeffVanishBelow_pow (coeffVanishBelow_one_iff.2 (h s)) (I s)

lemma coeff_monomialOfFamily_eq_zero_of_lt_degree {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) {I : σ →₀ ℕ} {d : ℕ} (hd : d < I.degree) :
    PowerSeries.coeff d (monomialOfFamily X I) = 0 := coeffVanishBelow_degree_monomialOfFamily h I d hd

lemma coeff_subst_eq_sum_of_subset {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) (G : MvPowerSeries σ P) (d : ℕ)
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

lemma coeff_subst_eq_coeff_sum_of_subset {X : σ → PowerSeries P} (h : ConstantCoeffsZero X) (G : MvPowerSeries σ P) (d : ℕ)
    (s : Finset (σ →₀ ℕ)) (hs : multiIndicesDegreeLe σ d ⊆ s) :
    PowerSeries.coeff d (subst X G) =
      PowerSeries.coeff d (∑ I ∈ s, PowerSeries.C (coeff I G) * monomialOfFamily X I) := by
  rw [coeff_subst_eq_sum_of_subset h G d s hs, map_sum]
  simp [PowerSeries.coeff_C_mul]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma weightedCoeffBounded_monomialOfFamily {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) {X : σ → PowerSeries P} (hX : ∀ s, WeightedCoeffBounded r (X s) θ)
    (I : σ →₀ ℕ) : WeightedCoeffBounded r (monomialOfFamily X I) (θ ^ I.degree) := by
  have hd : θ ^ I.degree = ∏ s ∈ I.support, θ ^ I s := by rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [monomialOfFamily_eq_prod_pow, hd]
  exact weightedCoeffBounded_prod _ hr _ (fun _ => pow_nonneg hθ _) _ fun s _ => weightedCoeffBounded_pow hr hθ (hX s) _

lemma weightedCoeffBounded_subst {r θ B : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hB : 0 ≤ B) {X : σ → PowerSeries P} (h0 : ConstantCoeffsZero X)
    (hX : ∀ s, WeightedCoeffBounded r (X s) θ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ * θ ^ I.degree ≤ B) :
    WeightedCoeffBounded r (subst X G) B := by
  intro d
  rw [coeff_subst_eq_coeff_sum_of_subset h0 G d (multiIndicesDegreeLe σ d) subset_rfl]
  refine weightedCoeffBounded_sum _ hr.le hB _ (fun I _ => ?_) d
  have := weightedCoeffBounded_mul hr (norm_nonneg _) (pow_nonneg hθ _) (weightedCoeffBounded_C (r := r) (coeff I G)) (weightedCoeffBounded_monomialOfFamily hr hθ hX I)
  exact this.mono (hG I)

lemma weightedCoeffBounded_prod_sub {ι : Type*} (S : Finset ι) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (a b : ι → PowerSeries P) (ha : ∀ i ∈ S, WeightedCoeffBounded r (a i) 1) (hb : ∀ i ∈ S, WeightedCoeffBounded r (b i) 1)
    (hab : ∀ i ∈ S, WeightedCoeffBounded r (a i - b i) δ) : WeightedCoeffBounded r (∏ i ∈ S, a i - ∏ i ∈ S, b i) δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using weightedCoeffBounded_zero r hδ
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a x * ∏ i ∈ S, a i - b x * ∏ i ∈ S, b i =
        a x * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a x - b x) * ∏ i ∈ S, b i := by ring
    rw [e]
    have hpb : WeightedCoeffBounded r (∏ i ∈ S, b i) 1 := by
      simpa using weightedCoeffBounded_prod S hr (fun _ => (1 : ℝ)) (fun _ => zero_le_one) b
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have h1 := weightedCoeffBounded_mul hr zero_le_one hδ (ha x (Finset.mem_insert_self _ _))
      (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        (fun i hi => hab i (Finset.mem_insert_of_mem hi)))
    have h2 := weightedCoeffBounded_mul hr hδ zero_le_one (hab x (Finset.mem_insert_self _ _)) hpb
    rw [one_mul] at h1; rw [mul_one] at h2
    exact weightedCoeffBounded_add h1 h2 hr.le

lemma coeffVanishBelow_prod_sub {ι : Type*} (S : Finset ι) {k : ℕ} (a b : ι → PowerSeries P)
    (hab : ∀ i ∈ S, CoeffVanishBelow k (a i - b i)) : CoeffVanishBelow k (∏ i ∈ S, a i - ∏ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; intro n _; simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a x * ∏ i ∈ S, a i - b x * ∏ i ∈ S, b i =
        a x * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a x - b x) * ∏ i ∈ S, b i := by ring
    rw [e]
    have h1 := coeffVanishBelow_mul (coeffVanishBelow_zero (a x)) (ih fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have h2 := coeffVanishBelow_mul (hab x (Finset.mem_insert_self _ _)) (coeffVanishBelow_zero (∏ i ∈ S, b i))
    rw [zero_add] at h1; rw [add_zero] at h2
    exact coeffVanishBelow_add h1 h2

lemma monomialOfFamily_eq_prod_prod_range (X : σ → PowerSeries P) (I : σ →₀ ℕ) :
    monomialOfFamily X I = ∏ s ∈ I.support, ∏ _j ∈ Finset.range (I s), X s := by
  rw [monomialOfFamily_eq_prod_pow]; simp [Finset.prod_const]

lemma weightedCoeffBounded_monomialOfFamily_sub {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) {X Y : σ → PowerSeries P} (hX : ∀ s, WeightedCoeffBounded r (X s) 1)
    (hY : ∀ s, WeightedCoeffBounded r (Y s) 1) (hXY : ∀ s, WeightedCoeffBounded r (X s - Y s) δ) (I : σ →₀ ℕ) :
    WeightedCoeffBounded r (monomialOfFamily X I - monomialOfFamily Y I) δ := by
  rw [monomialOfFamily_eq_prod_prod_range, monomialOfFamily_eq_prod_prod_range]
  have hp : ∀ (Z : σ → PowerSeries P), (∀ s, WeightedCoeffBounded r (Z s) 1) → ∀ s, WeightedCoeffBounded r (∏ _j ∈ Finset.range (I s), Z s) 1 :=
    fun Z hZ s => by
      have := weightedCoeffBounded_prod (Finset.range (I s)) hr (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => Z s) (fun _ _ => hZ s)
      simpa using this
  exact weightedCoeffBounded_prod_sub _ hr hδ _ _ (fun s _ => hp X hX s) (fun s _ => hp Y hY s) fun s _ =>
    weightedCoeffBounded_prod_sub _ hr hδ _ _ (fun _ _ => hX s) (fun _ _ => hY s) fun _ _ => hXY s

lemma coeffVanishBelow_monomialOfFamily_sub {k : ℕ} {X Y : σ → PowerSeries P} (hXY : ∀ s, CoeffVanishBelow k (X s - Y s)) (I : σ →₀ ℕ) :
    CoeffVanishBelow k (monomialOfFamily X I - monomialOfFamily Y I) := by
  rw [monomialOfFamily_eq_prod_prod_range, monomialOfFamily_eq_prod_prod_range]
  exact coeffVanishBelow_prod_sub _ _ _ fun s _ => coeffVanishBelow_prod_sub _ _ _ fun _ _ => hXY s

lemma weightedCoeffBounded_subst_sub {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hC : 0 ≤ C) {X Y : σ → PowerSeries P}
    (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y) (hX : ∀ s, WeightedCoeffBounded r (X s) 1) (hY : ∀ s, WeightedCoeffBounded r (Y s) 1)
    (hXY : ∀ s, WeightedCoeffBounded r (X s - Y s) δ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ ≤ C) :
    WeightedCoeffBounded r (subst X G - subst Y G) (C * δ) := by
  intro d
  rw [map_sub, coeff_subst_eq_coeff_sum_of_subset hX0 G d (multiIndicesDegreeLe σ d) subset_rfl,
    coeff_subst_eq_coeff_sum_of_subset hY0 G d (multiIndicesDegreeLe σ d) subset_rfl, ← map_sub, ← Finset.sum_sub_distrib]
  refine weightedCoeffBounded_sum _ hr.le (mul_nonneg hC hδ) _ (fun I _ => ?_) d
  rw [← mul_sub]
  exact (weightedCoeffBounded_mul hr (norm_nonneg _) hδ (weightedCoeffBounded_C (r := r) (coeff I G)) (weightedCoeffBounded_monomialOfFamily_sub hr hδ hX hY hXY I)).mono
    (mul_le_mul_of_nonneg_right (hG I) hδ)

lemma coeffVanishBelow_subst_sub {k : ℕ} {X Y : σ → PowerSeries P} (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y)
    (hXY : ∀ s, CoeffVanishBelow k (X s - Y s)) (G : MvPowerSeries σ P) : CoeffVanishBelow k (subst X G - subst Y G) := by
  intro d hd
  rw [map_sub, coeff_subst_eq_coeff_sum_of_subset hX0 G d (multiIndicesDegreeLe σ d) subset_rfl,
    coeff_subst_eq_coeff_sum_of_subset hY0 G d (multiIndicesDegreeLe σ d) subset_rfl, ← map_sub, ← Finset.sum_sub_distrib]
  refine coeffVanishBelow_sum _ _ (fun I _ => ?_) d hd
  rw [← mul_sub]
  simpa using coeffVanishBelow_mul (coeffVanishBelow_zero (PowerSeries.C (coeff I G))) (coeffVanishBelow_monomialOfFamily_sub hXY I)

lemma coeffVanishBelow_subst_of_coeff_eq_zero {k : ℕ} {X : σ → PowerSeries P} (hX0 : ConstantCoeffsZero X) {G : MvPowerSeries σ P}
    (hG : ∀ I : σ →₀ ℕ, I.degree < k → coeff I G = 0) : CoeffVanishBelow k (subst X G) := by
  intro d hd
  rw [coeff_subst_eq_sum_of_subset hX0 G d (multiIndicesDegreeLe σ d) subset_rfl]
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
  rw [monomialOfFamily_eq_prod_prod_range]; exact coeffTendstoZero_prod _ _ fun s _ => coeffTendstoZero_prod _ _ fun _ _ => hX s

lemma coeffTendstoZero_subst {θ C : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C) {X : σ → PowerSeries P} (h0 : ConstantCoeffsZero X)
    (hX : ∀ s, CoeffTendstoZero (X s)) (hXb : ∀ s, WeightedCoeffBounded 1 (X s) θ) {G : MvPowerSeries σ P}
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
  rw [coeff_subst_eq_sum_of_subset h0 G n (multiIndicesDegreeLe σ n) subset_rfl]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity : 0 ≤ ε / 2)
    fun I _ => ?_) (half_lt_self hε)
  rw [norm_mul]
  have hCe : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases hI : I ∈ multiIndicesDegreeLe σ K
  · exact (mul_le_mul (hG I) (hN n hn I hI) (norm_nonneg _) hC).trans hCe
  · have hdeg : K < I.degree := by rw [mem_multiIndicesDegreeLe] at hI; omega
    have h1 := weightedCoeffBounded_monomialOfFamily zero_lt_one hθ hXb I n
    rw [one_pow, mul_one] at h1
    refine (mul_le_mul (hG I) (h1.trans (pow_le_pow_of_le_one hθ hθ1.le hdeg.le)) (norm_nonneg _) hC).trans
      (le_trans (mul_le_mul_of_nonneg_left hK.le hC) hCe)

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
