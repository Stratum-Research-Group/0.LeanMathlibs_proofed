import Desingularization.SemistableReduction.LevelSubgroups.AffinoidCurveData

open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffsNormLE (c : ℝ) (f : PowerSeries P) : Prop := ∀ m, ‖PowerSeries.coeff m f‖ ≤ c

theorem CoeffsNormLE.mono {c d : ℝ} {f : PowerSeries P} (h : CoeffsNormLE c f) (hcd : c ≤ d) : CoeffsNormLE d f :=
  fun m => (h m).trans hcd

theorem CoeffsNormLE.nonneg {c : ℝ} {f : PowerSeries P} (h : CoeffsNormLE c f) : 0 ≤ c := (norm_nonneg _).trans (h 0)

theorem coeffsNormLE_zero {c : ℝ} (hc : 0 ≤ c) : CoeffsNormLE c (0 : PowerSeries P) := fun m => by simpa using hc

theorem CoeffsNormLE.add {c : ℝ} {f g : PowerSeries P} (hf : CoeffsNormLE c f) (hg : CoeffsNormLE c g) : CoeffsNormLE c (f + g) := fun m => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf m) (hg m))

theorem CoeffsNormLE.neg {c : ℝ} {f : PowerSeries P} (hf : CoeffsNormLE c f) : CoeffsNormLE c (-f) := fun m => by
  rw [map_neg, norm_neg]; exact hf m

theorem CoeffsNormLE.sub {c : ℝ} {f g : PowerSeries P} (hf : CoeffsNormLE c f) (hg : CoeffsNormLE c g) : CoeffsNormLE c (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem coeffsNormLE_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, CoeffsNormLE c (f i)) : CoeffsNormLE c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsNormLE_zero hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffsNormLE.mul {a b : ℝ} {f g : PowerSeries P} (hf : CoeffsNormLE a f) (hg : CoeffsNormLE b g) : CoeffsNormLE (a * b) (f * g) := by
  intro m
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hf.nonneg hg.nonneg) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hf.nonneg

theorem coeffsNormLE_one : CoeffsNormLE 1 (1 : PowerSeries P) := fun m => by
  rw [PowerSeries.coeff_one]; split_ifs <;> simp

theorem coeffsNormLE_C {a : P} {c : ℝ} (h : ‖a‖ ≤ c) : CoeffsNormLE c (PowerSeries.C a) := fun m => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact h
  · simpa using (norm_nonneg a).trans h

theorem CoeffsNormLE.pow {a : ℝ} {f : PowerSeries P} (hf : CoeffsNormLE a f) (n : ℕ) : CoeffsNormLE (a ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using (coeffsNormLE_one : CoeffsNormLE 1 (1 : PowerSeries P))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem CoeffsNormLE.mul_of_one_left {a : ℝ} {f g : PowerSeries P} (hf : CoeffsNormLE 1 f) (hg : CoeffsNormLE a g) : CoeffsNormLE a (f * g) :=
  (hf.mul hg).mono (le_of_eq (one_mul a))

theorem CoeffsNormLE.mul_of_one_right {a : ℝ} {f g : PowerSeries P} (hf : CoeffsNormLE a f) (hg : CoeffsNormLE 1 g) : CoeffsNormLE a (f * g) :=
  (hf.mul hg).mono (le_of_eq (mul_one a))

theorem coeffsNormLE_one_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) (h : ∀ i ∈ s, CoeffsNormLE 1 (f i)) :
    CoeffsNormLE 1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeffsNormLE_one : CoeffsNormLE 1 (1 : PowerSeries P))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_of_one_left (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffsNormLE_mul_sub_mul {δ : ℝ} {a b a' b' : PowerSeries P} (ha : CoeffsNormLE 1 a) (hb' : CoeffsNormLE 1 b')
    (h1 : CoeffsNormLE δ (a - a')) (h2 : CoeffsNormLE δ (b - b')) : CoeffsNormLE δ (a * b - a' * b') := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this]
  exact (ha.mul_of_one_left h2).add (h1.mul_of_one_right hb')

theorem coeffsNormLE_prod_sub_prod {ι : Type*} (s : Finset ι) (a b : ι → PowerSeries P) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, CoeffsNormLE 1 (a i)) (hb : ∀ i ∈ s, CoeffsNormLE 1 (b i)) (h : ∀ i ∈ s, CoeffsNormLE δ (a i - b i)) :
    CoeffsNormLE δ (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsNormLE_zero (P := P) hδ
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact coeffsNormLE_mul_sub_mul (ha x (Finset.mem_insert_self x s))
      (coeffsNormLE_one_prod s b fun i hi => hb i (Finset.mem_insert_of_mem hi)) (h x (Finset.mem_insert_self x s))
      (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffsNormLE_pow_sub_pow {a b : PowerSeries P} {δ : ℝ} (hδ : 0 ≤ δ) (ha : CoeffsNormLE 1 a) (hb : CoeffsNormLE 1 b)
    (h : CoeffsNormLE δ (a - b)) (n : ℕ) : CoeffsNormLE δ (a ^ n - b ^ n) := by
  have := coeffsNormLE_prod_sub_prod (Finset.range n) (fun _ => a) (fun _ => b) hδ (fun _ _ => ha) (fun _ _ => hb)
    (fun _ _ => h)
  simpa using this

theorem eq_zero_of_forall_coeffsNormLE {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {p : ℕ} (hp : 1 < p) {f : PowerSeries P}
    (h : ∀ n, CoeffsNormLE (ε ^ (p ^ n)) f) : f = 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [map_zero]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) fun n => ?_)
  exact (h n m).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)

theorem eq_zero_of_forall_norm_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {p : ℕ} (hp : 1 < p) {x : P}
    (h : ∀ n, ‖x‖ ≤ ε ^ (p ^ n)) : x = 0 := by
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) fun n => ?_)
  exact (h n).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def seriesWithCoeffs (N : Subfield P) : Subring (PowerSeries P) where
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

noncomputable def restrictedSeries (N : Subfield P) : Subring (PowerSeries P) := seriesWithCoeffs N ⊓ PowerSeries.IsRestricted.subring 1

theorem mem_restrictedSeries {N : Subfield P} {f : PowerSeries P} : f ∈ restrictedSeries N ↔
    (∀ m, PowerSeries.coeff m f ∈ N) ∧ Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0) := by
  rw [restrictedSeries, Subring.mem_inf]
  have h2 : f ∈ PowerSeries.IsRestricted.subring (R := P) 1 ↔ PowerSeries.IsRestricted 1 f := Iff.rfl
  rw [h2, PowerSeries.isRestricted_iff']
  simp only [one_pow, mul_one]
  exact Iff.rfl

theorem isRestrictedGaussNormLE_iff {N : Subfield P} {c : ℝ} {f : PowerSeries P} : IsRestrictedGaussNormLE N c f ↔ f ∈ restrictedSeries N ∧ CoeffsNormLE c f := by
  unfold IsRestrictedGaussNormLE CoeffsNormLE; rw [mem_restrictedSeries]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun m => (h1 m).1, h2⟩, fun m => (h1 m).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun m => ⟨h1 m, h3 m⟩, h2⟩

theorem C_mem_restrictedSeries {N : Subfield P} {a : P} (ha : a ∈ N) : PowerSeries.C a ∈ restrictedSeries N := by
  rw [restrictedSeries, Subring.mem_inf]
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

def boundedMonomial {q : ℕ} (x : Fin s → R) (I : Fin s → Fin q) : R := ∏ i, x i ^ (I i : ℕ)

theorem basisMonomial_eq_boundedMonomial {K : Type u} [Field K] {q : ℕ} (x : Fin s → K) (I : Fin s → Fin q) : basisMonomial x I = boundedMonomial x I := rfl

variable {p : ℕ}

def digitSum (hp : 1 < p) (I J : Fin s → Fin p) : Fin s → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ (by omega)⟩

theorem val_add_val_div_lt (hp : 1 < p) (a b : Fin p) : ((a : ℕ) + b) / p < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have ha := a.isLt; have hb := b.isLt
  nlinarith

def carry (hp : 1 < p) (I J : Fin s → Fin p) : Fin s → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) / p, val_add_val_div_lt hp _ _⟩

theorem boundedMonomial_mul (hp : 1 < p) (x : Fin s → R) (I J : Fin s → Fin p) :
    boundedMonomial x I * boundedMonomial x J = boundedMonomial x (digitSum hp I J) * boundedMonomial x (carry hp I J) ^ p := by
  unfold boundedMonomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [digitSum, carry]
  rw [← pow_mul, ← pow_add, ← pow_add, Nat.mod_add_div']

theorem boundedMonomial_zero {q : ℕ} (hq : 0 < q) (x : Fin s → R) : boundedMonomial x (fun _ => (⟨0, hq⟩ : Fin q)) = 1 := by
  simp [boundedMonomial]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def coeffLimit (f : ℕ → PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m => limUnder atTop fun n => PowerSeries.coeff m (f n)

variable {ε : ℝ} {p : ℕ}

theorem pow_pow_le_pow_pow_of_le (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {n k : ℕ} (hnk : n ≤ k) :
    ε ^ (p ^ k) ≤ ε ^ (p ^ n) :=
  pow_le_pow_of_le_one h0 h1.le (Nat.pow_le_pow_right (by omega) hnk)

theorem pow_pow_succ (p n : ℕ) : ε ^ (p ^ (n + 1)) = (ε ^ (p ^ n)) ^ p := by
  rw [← pow_mul, pow_succ]

theorem norm_coeff_sub_le_of_cauchy (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffsNormLE (ε ^ (p ^ n)) (f (n + 1) - f n)) (m n k : ℕ) (hnk : n ≤ k) :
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

theorem tendsto_coeff_coeffLimit (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffsNormLE (ε ^ (p ^ n)) (f (n + 1) - f n)) (m : ℕ) :
    Tendsto (fun n => PowerSeries.coeff m (f n)) atTop (𝓝 (PowerSeries.coeff m (coeffLimit f))) := by
  rw [coeffLimit, PowerSeries.coeff_mk]
  have hc : CauchySeq fun n => PowerSeries.coeff m (f n) := by
    refine cauchySeq_of_le_geometric ε 1 h1 fun n => ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub, ← map_sub, one_mul]
    exact (hf n m).trans (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem coeffsNormLE_coeffLimit_sub (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {f : ℕ → PowerSeries P}
    (hf : ∀ n, CoeffsNormLE (ε ^ (p ^ n)) (f (n + 1) - f n)) (n : ℕ) : CoeffsNormLE (ε ^ (p ^ n)) (coeffLimit f - f n) := by
  intro m
  rw [map_sub]
  refine le_of_tendsto (((tendsto_coeff_coeffLimit h0 h1 hp hf m).sub_const (PowerSeries.coeff m (f n))).norm) ?_
  exact eventually_atTop.2 ⟨n, fun k hk => norm_coeff_sub_le_of_cauchy h0 h1 hp hf m n k hk⟩

theorem coeffLimit_mem_restrictedSeries (h0 : 0 ≤ ε) (h1 : ε < 1) (hp : 1 < p) {N : Subfield P} (hN : IsClosed (N : Set P))
    {f : ℕ → PowerSeries P} (hf : ∀ n, CoeffsNormLE (ε ^ (p ^ n)) (f (n + 1) - f n)) (hR : ∀ n, f n ∈ restrictedSeries N) :
    coeffLimit f ∈ restrictedSeries N := by
  rw [mem_restrictedSeries]
  refine ⟨fun m => hN.mem_of_tendsto (tendsto_coeff_coeffLimit h0 h1 hp hf m)
    (Eventually.of_forall fun n => (mem_restrictedSeries.1 (hR n)).1 m), ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη h1
  have hn' : ε ^ (p ^ n) < η :=
    lt_of_le_of_lt (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self hp).le) hn
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (mem_restrictedSeries.1 (hR n)).2 η hη
  refine ⟨M, fun m hm => ?_⟩
  have h2 := hM m hm
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h2 ⊢
  have e : PowerSeries.coeff m (coeffLimit f) =
      PowerSeries.coeff m (coeffLimit f - f n) + PowerSeries.coeff m (f n) := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (lt_of_le_of_lt (coeffsNormLE_coeffLimit_sub h0 h1 hp hf n m) hn') h2)

end
