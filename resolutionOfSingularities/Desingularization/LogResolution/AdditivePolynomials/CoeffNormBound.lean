import Desingularization.LogResolution.AdditivePolynomials.ValuedFieldEmbedding
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffNormLe (c : ℝ) (f : PowerSeries P) : Prop := ∀ m, ‖PowerSeries.coeff m f‖ ≤ c

theorem CoeffNormLe.mono {c d : ℝ} {f : PowerSeries P} (h : CoeffNormLe c f) (hcd : c ≤ d) : CoeffNormLe d f :=
  fun m => (h m).trans hcd

theorem CoeffNormLe.nonneg {c : ℝ} {f : PowerSeries P} (h : CoeffNormLe c f) : 0 ≤ c := (norm_nonneg _).trans (h 0)

theorem coeffNormLe_zero {c : ℝ} (hc : 0 ≤ c) : CoeffNormLe c (0 : PowerSeries P) := fun m => by simpa using hc

theorem CoeffNormLe.add {c : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe c f) (hg : CoeffNormLe c g) : CoeffNormLe c (f + g) := fun m => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf m) (hg m))

theorem CoeffNormLe.neg {c : ℝ} {f : PowerSeries P} (hf : CoeffNormLe c f) : CoeffNormLe c (-f) := fun m => by
  rw [map_neg, norm_neg]; exact hf m

theorem CoeffNormLe.sub {c : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe c f) (hg : CoeffNormLe c g) : CoeffNormLe c (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem coeffNormLe_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, CoeffNormLe c (f i)) : CoeffNormLe c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_zero hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffNormLe.mul {a b : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe a f) (hg : CoeffNormLe b g) : CoeffNormLe (a * b) (f * g) := by
  intro m
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hf.nonneg hg.nonneg) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hf.nonneg

theorem coeffNormLe_one : CoeffNormLe 1 (1 : PowerSeries P) := fun m => by
  rw [PowerSeries.coeff_one]; split_ifs <;> simp

theorem coeffNormLe_C {a : P} {c : ℝ} (h : ‖a‖ ≤ c) : CoeffNormLe c (PowerSeries.C a) := fun m => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact h
  · simpa using (norm_nonneg a).trans h

theorem CoeffNormLe.pow {a : ℝ} {f : PowerSeries P} (hf : CoeffNormLe a f) (n : ℕ) : CoeffNormLe (a ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : PowerSeries P))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem CoeffNormLe.one_mul {a : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe 1 f) (hg : CoeffNormLe a g) : CoeffNormLe a (f * g) :=
  (hf.mul hg).mono (le_of_eq (_root_.one_mul a))

theorem CoeffNormLe.mul_one {a : ℝ} {f g : PowerSeries P} (hf : CoeffNormLe a f) (hg : CoeffNormLe 1 g) : CoeffNormLe a (f * g) :=
  (hf.mul hg).mono (le_of_eq (_root_.mul_one a))

theorem coeffNormLe_one_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) (h : ∀ i ∈ s, CoeffNormLe 1 (f i)) :
    CoeffNormLe 1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeffNormLe_one : CoeffNormLe 1 (1 : PowerSeries P))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).one_mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffNormLe_mul_sub {δ : ℝ} {a b a' b' : PowerSeries P} (ha : CoeffNormLe 1 a) (hb' : CoeffNormLe 1 b')
    (h1 : CoeffNormLe δ (a - a')) (h2 : CoeffNormLe δ (b - b')) : CoeffNormLe δ (a * b - a' * b') := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this]
  exact (ha.one_mul h2).add (h1.mul_one hb')

theorem coeffNormLe_prod_sub {ι : Type*} (s : Finset ι) (a b : ι → PowerSeries P) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, CoeffNormLe 1 (a i)) (hb : ∀ i ∈ s, CoeffNormLe 1 (b i)) (h : ∀ i ∈ s, CoeffNormLe δ (a i - b i)) :
    CoeffNormLe δ (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_zero (P := P) hδ
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact coeffNormLe_mul_sub (ha x (Finset.mem_insert_self x s))
      (coeffNormLe_one_prod s b fun i hi => hb i (Finset.mem_insert_of_mem hi)) (h x (Finset.mem_insert_self x s))
      (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffNormLe_pow_sub {a b : PowerSeries P} {δ : ℝ} (hδ : 0 ≤ δ) (ha : CoeffNormLe 1 a) (hb : CoeffNormLe 1 b)
    (h : CoeffNormLe δ (a - b)) (n : ℕ) : CoeffNormLe δ (a ^ n - b ^ n) := by
  have := coeffNormLe_prod_sub (Finset.range n) (fun _ => a) (fun _ => b) hδ (fun _ _ => ha) (fun _ _ => hb)
    (fun _ _ => h)
  simpa using this

theorem eq_zero_of_coeffNormLe_pow_pow {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {p : ℕ} (hp : 1 < p) {f : PowerSeries P}
    (h : ∀ n, CoeffNormLe (ε ^ (p ^ n)) f) : f = 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [map_zero]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) fun n => ?_)
  exact (h n m).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)

theorem eq_zero_of_norm_le_pow_pow {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {p : ℕ} (hp : 1 < p) {x : P}
    (h : ∀ n, ‖x‖ ≤ ε ^ (p ^ n)) : x = 0 := by
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) fun n => ?_)
  exact (h n).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def coeffSubring (N : Subfield P) : Subring (PowerSeries P) where
  carrier := {f | ∀ m, PowerSeries.coeff m f ∈ N}
  mul_mem' {f g} hf hg m := by
    rw [PowerSeries.coeff_mul]; exact sum_mem fun x _ => mul_mem (hf _) (hg _)
  one_mem' m := by
    rw [PowerSeries.coeff_one]; split_ifs
    · exact one_mem N
    · exact zero_mem N
  add_mem' {f g} hf hg m := by rw [map_add]; exact add_mem (hf m) (hg m)
  zero_mem' m := by rw [map_zero]; exact zero_mem N
  neg_mem' {f} hf m := by rw [map_neg]; exact neg_mem (hf m)

noncomputable def restrictedSubring (N : Subfield P) : Subring (PowerSeries P) := coeffSubring N ⊓ PowerSeries.IsRestricted.subring 1

theorem mem_restrictedSubring {N : Subfield P} {f : PowerSeries P} : f ∈ restrictedSubring N ↔
    (∀ m, PowerSeries.coeff m f ∈ N) ∧ Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0) := by
  rw [restrictedSubring, Subring.mem_inf]
  have h2 : f ∈ PowerSeries.IsRestricted.subring (R := P) 1 ↔ PowerSeries.IsRestricted 1 f := Iff.rfl
  rw [h2, PowerSeries.isRestricted_iff']
  simp only [one_pow, mul_one]
  exact Iff.rfl

theorem isRestrictedSeriesLE_iff {N : Subfield P} {c : ℝ} {f : PowerSeries P} : IsRestrictedSeriesLE N c f ↔ f ∈ restrictedSubring N ∧ CoeffNormLe c f := by
  unfold IsRestrictedSeriesLE CoeffNormLe; rw [mem_restrictedSubring]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun m => (h1 m).1, h2⟩, fun m => (h1 m).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun m => ⟨h1 m, h3 m⟩, h2⟩

theorem C_mem_restrictedSubring {N : Subfield P} {a : P} (ha : a ∈ N) : PowerSeries.C a ∈ restrictedSubring N := by
  rw [restrictedSubring, Subring.mem_inf]
  refine ⟨fun m => ?_, PowerSeries.isRestricted_C 1 a⟩
  rw [PowerSeries.coeff_C]; split_ifs
  · exact ha
  · exact zero_mem N

end

section
variable {P : Type u} [Field P]

instance instCharPPowerSeries (p : ℕ) [CharP P p] : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries P)).injective p

end

section
variable {R : Type*} [CommRing R] {s : ℕ}

def digitMonomial {q : ℕ} (x : Fin s → R) (I : Fin s → Fin q) : R := ∏ i, x i ^ (I i : ℕ)

theorem evalMonomial_eq_digitMonomial {K : Type u} [Field K] {q : ℕ} (x : Fin s → K) (I : Fin s → Fin q) : evalMonomial x I = digitMonomial x I := rfl

variable {p : ℕ}

def addDigit (hp : 1 < p) (I J : Fin s → Fin p) : Fin s → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ (by omega)⟩

theorem add_div_lt_of_fin (hp : 1 < p) (a b : Fin p) : ((a : ℕ) + b) / p < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have ha := a.isLt; have hb := b.isLt
  nlinarith

def addCarry (hp : 1 < p) (I J : Fin s → Fin p) : Fin s → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) / p, add_div_lt_of_fin hp _ _⟩

theorem digitMonomial_mul (hp : 1 < p) (x : Fin s → R) (I J : Fin s → Fin p) :
    digitMonomial x I * digitMonomial x J = digitMonomial x (addDigit hp I J) * digitMonomial x (addCarry hp I J) ^ p := by
  unfold digitMonomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [addDigit, addCarry]
  rw [← pow_mul, ← pow_add, ← pow_add, Nat.mod_add_div']

theorem digitMonomial_zero {q : ℕ} (hq : 0 < q) (x : Fin s → R) : digitMonomial x (fun _ => (⟨0, hq⟩ : Fin q)) = 1 := by
  simp [digitMonomial]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def coeffwiseLimit (f : ℕ → PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m => limUnder atTop fun n => PowerSeries.coeff m (f n)

variable {ε : ℝ} {p : ℕ}

theorem pow_pow_le_pow_pow_of_le (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {n k : ℕ} (hnk : n ≤ k) :
    ε ^ (p ^ k) ≤ ε ^ (p ^ n) :=
  pow_le_pow_of_le_one h0 h1.le (Nat.pow_le_pow_right (by omega) hnk)

theorem pow_pow_succ (p n : ℕ) : ε ^ (p ^ (n + 1)) = (ε ^ (p ^ n)) ^ p := by
  rw [← pow_mul, pow_succ]

theorem norm_coeff_sub_le_of_le (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (m n k : ℕ) (hnk : n ≤ k) :
    ‖PowerSeries.coeff m (f k) - PowerSeries.coeff m (f n)‖ ≤ ε ^ (p ^ n) := by
  induction k, hnk using Nat.le_induction with
  | base => simpa using pow_nonneg h0 _
  | succ k hk ih =>
    have e : PowerSeries.coeff m (f (k+1)) - PowerSeries.coeff m (f n) =
        PowerSeries.coeff m (f (k+1) - f k) + (PowerSeries.coeff m (f k) - PowerSeries.coeff m (f n)) := by
      rw [map_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hf k m).trans (pow_pow_le_pow_pow_of_le h0 h1 hp hk)) ih)

theorem tendsto_coeff_coeffwiseLimit (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (m : ℕ) :
    Tendsto (fun n => PowerSeries.coeff m (f n)) atTop (𝓝 (PowerSeries.coeff m (coeffwiseLimit f))) := by
  rw [coeffwiseLimit, PowerSeries.coeff_mk]
  have hc : CauchySeq fun n => PowerSeries.coeff m (f n) := by
    refine cauchySeq_of_le_geometric ε 1 h1 fun n => ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub, ← map_sub, one_mul]
    exact (hf n m).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem coeffNormLe_coeffwiseLimit_sub (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (n : ℕ) : CoeffNormLe (ε ^ (p ^ n)) (coeffwiseLimit f - f n) := by
  intro m
  rw [map_sub]
  refine le_of_tendsto (((tendsto_coeff_coeffwiseLimit h0 h1 hp hf m).sub_const (PowerSeries.coeff m (f n))).norm) ?_
  exact eventually_atTop.2 ⟨n, fun k hk => norm_coeff_sub_le_of_le h0 h1 hp hf m n k hk⟩

theorem coeffwiseLimit_mem_restrictedSubring (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {N : Subfield P} (hN : IsClosed (N : Set P))
    {f : ℕ → PowerSeries P} (hf : ∀ n, CoeffNormLe (ε ^ (p ^ n)) (f (n + 1) - f n)) (hR : ∀ n, f n ∈ restrictedSubring N) :
    coeffwiseLimit f ∈ restrictedSubring N := by
  rw [mem_restrictedSubring]
  refine ⟨fun m => hN.mem_of_tendsto (tendsto_coeff_coeffwiseLimit h0 h1 hp hf m)
    (Eventually.of_forall fun n => (mem_restrictedSubring.1 (hR n)).1 m), ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη h1
  have hn' : ε ^ (p ^ n) < η :=
    lt_of_le_of_lt (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le) hn
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (mem_restrictedSubring.1 (hR n)).2 η hη
  refine ⟨M, fun m hm => ?_⟩
  have h2 := hM m hm
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h2 ⊢
  have e : PowerSeries.coeff m (coeffwiseLimit f) =
      PowerSeries.coeff m (coeffwiseLimit f - f n) + PowerSeries.coeff m (f n) := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (lt_of_le_of_lt (coeffNormLe_coeffwiseLimit_sub h0 h1 hp hf n m) hn') h2)

end
