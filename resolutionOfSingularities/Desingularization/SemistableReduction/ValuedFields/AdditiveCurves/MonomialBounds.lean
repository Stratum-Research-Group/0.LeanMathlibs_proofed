import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BoundedAdjugate
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {σ : Type*} [DecidableEq σ]

noncomputable def weightFunction (w : σ → ℝ≥0) (e : σ →₀ ℕ) : ℝ≥0 := e.prod (fun s k => w s ^ k)

theorem weightFunction_add (w : σ → ℝ≥0) (e₁ e₂ : σ →₀ ℕ) : weightFunction w (e₁ + e₂) = weightFunction w e₁ * weightFunction w e₂ := by
  classical
  unfold weightFunction
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem weightFunction_zero (w : σ → ℝ≥0) : weightFunction w 0 = 1 := by simp [weightFunction]

variable (v) in
noncomputable def monomialWeight (w : σ → ℝ≥0) (f : MvPowerSeries σ K) (e : σ →₀ ℕ) : ℝ≥0 :=
  v (MvPowerSeries.coeff e f) * weightFunction w e

variable (v) in
def boundMonomial (w : σ → ℝ≥0) (f : MvPowerSeries σ K) (B : ℝ≥0) (d : ℕ) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree ≤ d → monomialWeight v w f e ≤ B

def order (N : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < N → MvPowerSeries.coeff e f = 0

theorem isMonomialBounded_mono {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {A B : ℝ≥0} {d d' : ℕ}
    (h : boundMonomial v w f A d) (hAB : A ≤ B) (hd : d' ≤ d) : boundMonomial v w f B d' :=
  fun e he => (h e (he.trans hd)).trans hAB

theorem isMonomialBounded_zero (w : σ → ℝ≥0) (B : ℝ≥0) (d : ℕ) : boundMonomial v w (0 : MvPowerSeries σ K) B d :=
  fun e _ => by simp [monomialWeight]

theorem isMonomialBounded_add {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : boundMonomial v w f B d) (hg : boundMonomial v w g B d) : boundMonomial v w (f + g) B d := by
  intro e he
  simp only [monomialWeight, map_add]
  calc v (MvPowerSeries.coeff e f + MvPowerSeries.coeff e g) * weightFunction w e
      ≤ max (v (MvPowerSeries.coeff e f)) (v (MvPowerSeries.coeff e g)) * weightFunction w e :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le
    _ = max (monomialWeight v w f e) (monomialWeight v w g e) := max_mul_of_nonneg _ _ zero_le
    _ ≤ B := max_le (hf e he) (hg e he)

theorem isMonomialBounded_neg {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : boundMonomial v w f B d) : boundMonomial v w (-f) B d := fun e he => by
  simpa [monomialWeight, v.map_neg] using hf e he

theorem isMonomialBounded_sub {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : boundMonomial v w f B d) (hg : boundMonomial v w g B d) : boundMonomial v w (f - g) B d := by
  rw [sub_eq_add_neg]
  exact isMonomialBounded_add hf (isMonomialBounded_neg hg)

theorem isMonomialBounded_sum {ι : Type*} (s : Finset ι) {w : σ → ℝ≥0} (f : ι → MvPowerSeries σ K) {B : ℝ≥0}
    {d : ℕ} (h : ∀ i ∈ s, boundMonomial v w (f i) B d) : boundMonomial v w (∑ i ∈ s, f i) B d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomialBounded_zero w B d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMonomialBounded_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem weightMonomial_mul_le {w : σ → ℝ≥0} (f g : MvPowerSeries σ K) (e : σ →₀ ℕ) (B : ℝ≥0)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, monomialWeight v w f p.1 * monomialWeight v w g p.2 ≤ B) :
    monomialWeight v w (f * g) e ≤ B := by
  rw [monomialWeight, MvPowerSeries.coeff_mul]
  refine sum_le _ _ _ _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  calc v (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) * weightFunction w e
      = monomialWeight v w f p.1 * monomialWeight v w g p.2 := by rw [← hs, weightFunction_add, map_mul, monomialWeight, monomialWeight]; ring
    _ ≤ B := h p hp

theorem isMonomialBounded_mul {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ≥0} {d : ℕ}
    (hf : boundMonomial v w f A d) (hg : boundMonomial v w g B d) : boundMonomial v w (f * g) (A * B) d := by
  intro e he
  refine weightMonomial_mul_le f g e _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hdeg := congrArg Finsupp.degree hs
  rw [map_add] at hdeg
  have h1 : p.1.degree ≤ d := by omega
  have h2 : p.2.degree ≤ d := by omega
  exact mul_le_mul (hf _ h1) (hg _ h2) zero_le zero_le

theorem isMonomialBounded_mul_order {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ≥0} {d : ℕ}
    (h0 : order 1 f) (hf : boundMonomial v w f A (d + 1)) (hg : boundMonomial v w g B d) :
    boundMonomial v w (f * g) (A * B) (d + 1) := by
  intro e he
  refine weightMonomial_mul_le f g e _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hdeg := congrArg Finsupp.degree hs
  rw [map_add] at hdeg
  by_cases hp1 : p.1.degree = 0
  · have : p.1 = 0 := (Finsupp.degree_eq_zero_iff _).1 hp1
    simp [monomialWeight, this, h0 0 (by simp)]
  · exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) zero_le zero_le

theorem order_mul {f g : MvPowerSeries σ K} {p q : ℕ} (hf : order p f) (hg : order q g) :
    order (p + q) (f * g) := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hdeg := congrArg Finsupp.degree hs
  rw [map_add] at hdeg
  by_cases h1 : x.1.degree < p
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem order_zero_le (f : MvPowerSeries σ K) : order 0 f :=
  fun _ he => absurd he (Nat.not_lt_zero _)

theorem order_pow {f : MvPowerSeries σ K} (hf : order 1 f) (n : ℕ) : order n (f ^ n) := by
  induction n with
  | zero => exact order_zero_le _
  | succ n ih =>
    rw [pow_succ]
    exact order_mul ih hf

theorem order_add {f g : MvPowerSeries σ K} {N : ℕ} (hf : order N f) (hg : order N g) : order N (f + g) :=
  fun e he => by rw [map_add, hf e he, hg e he, add_zero]

theorem order_mono {f : MvPowerSeries σ K} {N M : ℕ} (hf : order N f) (h : M ≤ N) : order M f :=
  fun e he => hf e (lt_of_lt_of_le he h)

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {σ : Type*} [DecidableEq σ]

theorem isMonomialBounded_one (w : σ → ℝ≥0) (d : ℕ) : boundMonomial v w (1 : MvPowerSeries σ K) 1 d := by
  intro e _
  simp only [monomialWeight, MvPowerSeries.coeff_one]
  split_ifs with h
  · simp [h, weightFunction_zero]
  · simp

theorem isMonomialBounded_pow {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : boundMonomial v w f B d) (n : ℕ) : boundMonomial v w (f ^ n) (B ^ n) d := by
  induction n with
  | zero => simpa using isMonomialBounded_one w d
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact isMonomialBounded_mul ih hf

theorem monomialPow_eq {τ' : Type*} (a : τ' → MvPowerSeries σ K) (D : τ' →₀ ℕ) :
    (D.prod fun s e => a s ^ e) = ∏ s ∈ D.support, a s ^ D s := rfl

theorem order_monomialPow {τ' : Type*} (a : τ' → MvPowerSeries σ K) (ha : ∀ s, order 1 (a s))
    (D : τ' →₀ ℕ) : order D.degree (D.prod fun s e => a s ^ e) := by
  classical
  rw [monomialPow_eq, Finsupp.degree_apply]
  induction D.support using Finset.induction_on with
  | empty => simpa using order_zero_le (1 : MvPowerSeries σ K)
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact order_mul (order_pow (ha x) _) ih

theorem isMonomialBounded_monomialPow {τ' : Type*} {w : σ → ℝ≥0} (a : τ' → MvPowerSeries σ K) (w' : τ' → ℝ≥0)
    {d : ℕ} (ha : ∀ s, boundMonomial v w (a s) (w' s) d) (D : τ' →₀ ℕ) :
    boundMonomial v w (D.prod fun s e => a s ^ e) (weightFunction w' D) d := by
  classical
  rw [monomialPow_eq, weightFunction]
  show boundMonomial v w (∏ s ∈ D.support, a s ^ D s) (∏ s ∈ D.support, w' s ^ D s) d
  induction D.support using Finset.induction_on with
  | empty => simpa using isMonomialBounded_one (v := v) w d
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact isMonomialBounded_mul (isMonomialBounded_pow (ha x) _) ih

theorem isMonomialBounded_subst {τ' : Type*} {w : σ → ℝ≥0} (a : τ' → MvPowerSeries σ K)
    (ha : MvPowerSeries.HasSubst a) (ha1 : ∀ s, order 1 (a s)) (w' : τ' → ℝ≥0) {d : ℕ}
    (hab : ∀ s, boundMonomial v w (a s) (w' s) d) (F : MvPowerSeries τ' K) (B : ℝ≥0)
    (hF : ∀ D : τ' →₀ ℕ, D.degree ≤ d → monomialWeight v w' F D ≤ B) :
    boundMonomial v w (MvPowerSeries.subst a F) B d := by
  intro e he
  rw [monomialWeight, MvPowerSeries.coeff_subst ha, finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite ha F e)]
  refine sum_le _ _ _ _ (fun D _ => ?_)
  rw [smul_eq_mul, map_mul, mul_assoc]
  by_cases hD : e.degree < D.degree
  · rw [order_monomialPow a ha1 D e hD]
    simp
  · have h1 := isMonomialBounded_monomialPow a w' hab D e he
    rw [monomialWeight] at h1
    calc v (MvPowerSeries.coeff D F) * (v (MvPowerSeries.coeff e (D.prod fun s e => a s ^ e)) * weightFunction w e)
        ≤ v (MvPowerSeries.coeff D F) * weightFunction w' D := mul_le_mul_of_nonneg_left h1 zero_le
      _ ≤ B := hF D (by omega)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
