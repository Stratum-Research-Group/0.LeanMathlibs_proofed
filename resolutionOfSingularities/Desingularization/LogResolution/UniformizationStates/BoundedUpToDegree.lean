import Desingularization.LogResolution.UniformizationStates.BoundedAdjugate
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {σ : Type*} [DecidableEq σ]

noncomputable def monomialWeight (w : σ → ℝ≥0) (e : σ →₀ ℕ) : ℝ≥0 := e.prod (fun s k => w s ^ k)

theorem monomialWeight_add (w : σ → ℝ≥0) (e₁ e₂ : σ →₀ ℕ) : monomialWeight w (e₁ + e₂) = monomialWeight w e₁ * monomialWeight w e₂ := by
  classical
  unfold monomialWeight
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem monomialWeight_zero (w : σ → ℝ≥0) : monomialWeight w 0 = 1 := by simp [monomialWeight]

variable (v) in
noncomputable def mvWeightedValue (w : σ → ℝ≥0) (f : MvPowerSeries σ K) (e : σ →₀ ℕ) : ℝ≥0 :=
  v (MvPowerSeries.coeff e f) * monomialWeight w e

variable (v) in
def WeightedCoeffBoundedUpToDegree (w : σ → ℝ≥0) (f : MvPowerSeries σ K) (B : ℝ≥0) (d : ℕ) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree ≤ d → mvWeightedValue v w f e ≤ B

def HasOrderAtLeast (N : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < N → MvPowerSeries.coeff e f = 0

theorem weightedCoeffBoundedUpToDegree_mono {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {A B : ℝ≥0} {d d' : ℕ}
    (h : WeightedCoeffBoundedUpToDegree v w f A d) (hAB : A ≤ B) (hd : d' ≤ d) : WeightedCoeffBoundedUpToDegree v w f B d' :=
  fun e he => (h e (he.trans hd)).trans hAB

theorem weightedCoeffBoundedUpToDegree_zero (w : σ → ℝ≥0) (B : ℝ≥0) (d : ℕ) : WeightedCoeffBoundedUpToDegree v w (0 : MvPowerSeries σ K) B d :=
  fun e _ => by simp [mvWeightedValue]

theorem weightedCoeffBoundedUpToDegree_add {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) (hg : WeightedCoeffBoundedUpToDegree v w g B d) : WeightedCoeffBoundedUpToDegree v w (f + g) B d := by
  intro e he
  simp only [mvWeightedValue, map_add]
  calc v (MvPowerSeries.coeff e f + MvPowerSeries.coeff e g) * monomialWeight w e
      ≤ max (v (MvPowerSeries.coeff e f)) (v (MvPowerSeries.coeff e g)) * monomialWeight w e :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le
    _ = max (mvWeightedValue v w f e) (mvWeightedValue v w g e) := max_mul_of_nonneg _ _ zero_le
    _ ≤ B := max_le (hf e he) (hg e he)

theorem weightedCoeffBoundedUpToDegree_neg {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) : WeightedCoeffBoundedUpToDegree v w (-f) B d := fun e he => by
  simpa [mvWeightedValue, v.map_neg] using hf e he

theorem weightedCoeffBoundedUpToDegree_sub {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) (hg : WeightedCoeffBoundedUpToDegree v w g B d) : WeightedCoeffBoundedUpToDegree v w (f - g) B d := by
  rw [sub_eq_add_neg]; exact weightedCoeffBoundedUpToDegree_add hf (weightedCoeffBoundedUpToDegree_neg hg)

theorem weightedCoeffBoundedUpToDegree_sum {ι : Type*} (s : Finset ι) {w : σ → ℝ≥0} (f : ι → MvPowerSeries σ K) {B : ℝ≥0}
    {d : ℕ} (h : ∀ i ∈ s, WeightedCoeffBoundedUpToDegree v w (f i) B d) : WeightedCoeffBoundedUpToDegree v w (∑ i ∈ s, f i) B d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBoundedUpToDegree_zero w B d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact weightedCoeffBoundedUpToDegree_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem mvWeightedValue_mul_le {w : σ → ℝ≥0} (f g : MvPowerSeries σ K) (e : σ →₀ ℕ) (B : ℝ≥0)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, mvWeightedValue v w f p.1 * mvWeightedValue v w g p.2 ≤ B) :
    mvWeightedValue v w (f * g) e ≤ B := by
  rw [mvWeightedValue, MvPowerSeries.coeff_mul]
  refine valuation_sum_mul_le _ _ _ _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  calc v (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) * monomialWeight w e
      = mvWeightedValue v w f p.1 * mvWeightedValue v w g p.2 := by rw [← hs, monomialWeight_add, map_mul, mvWeightedValue, mvWeightedValue]; ring
    _ ≤ B := h p hp

theorem weightedCoeffBoundedUpToDegree_mul {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f A d) (hg : WeightedCoeffBoundedUpToDegree v w g B d) : WeightedCoeffBoundedUpToDegree v w (f * g) (A * B) d := by
  intro e he
  refine mvWeightedValue_mul_le f g e _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have h1 : p.1.degree ≤ d := by
    have := congrArg Finsupp.degree hs; rw [map_add] at this; omega
  have h2 : p.2.degree ≤ d := by
    have := congrArg Finsupp.degree hs; rw [map_add] at this; omega
  exact mul_le_mul (hf _ h1) (hg _ h2) zero_le zero_le

theorem weightedCoeffBoundedUpToDegree_mul_of_hasOrderAtLeast_one {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ≥0} {d : ℕ}
    (h0 : HasOrderAtLeast 1 f) (hf : WeightedCoeffBoundedUpToDegree v w f A (d + 1)) (hg : WeightedCoeffBoundedUpToDegree v w g B d) :
    WeightedCoeffBoundedUpToDegree v w (f * g) (A * B) (d + 1) := by
  intro e he
  refine mvWeightedValue_mul_le f g e _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hdeg := congrArg Finsupp.degree hs; rw [map_add] at hdeg
  by_cases hp1 : p.1.degree = 0
  · have : p.1 = 0 := (Finsupp.degree_eq_zero_iff _).1 hp1
    simp [mvWeightedValue, this, h0 0 (by simp)]
  · exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) zero_le zero_le

theorem hasOrderAtLeast_mul {f g : MvPowerSeries σ K} {p q : ℕ} (hf : HasOrderAtLeast p f) (hg : HasOrderAtLeast q g) :
    HasOrderAtLeast (p + q) (f * g) := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hdeg := congrArg Finsupp.degree hs; rw [map_add] at hdeg
  by_cases h1 : x.1.degree < p
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem hasOrderAtLeast_zero_left (f : MvPowerSeries σ K) : HasOrderAtLeast 0 f := fun e he => absurd he (Nat.not_lt_zero _)

theorem hasOrderAtLeast_pow {f : MvPowerSeries σ K} (hf : HasOrderAtLeast 1 f) (n : ℕ) : HasOrderAtLeast n (f ^ n) := by
  induction n with
  | zero => exact hasOrderAtLeast_zero_left _
  | succ n ih => rw [pow_succ]; exact hasOrderAtLeast_mul ih hf

theorem hasOrderAtLeast_add {f g : MvPowerSeries σ K} {N : ℕ} (hf : HasOrderAtLeast N f) (hg : HasOrderAtLeast N g) : HasOrderAtLeast N (f + g) :=
  fun e he => by rw [map_add, hf e he, hg e he, add_zero]

theorem hasOrderAtLeast_mono {f : MvPowerSeries σ K} {N M : ℕ} (hf : HasOrderAtLeast N f) (h : M ≤ N) : HasOrderAtLeast M f :=
  fun e he => hf e (lt_of_lt_of_le he h)

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {σ : Type*} [DecidableEq σ]

theorem weightedCoeffBoundedUpToDegree_one (w : σ → ℝ≥0) (d : ℕ) : WeightedCoeffBoundedUpToDegree v w (1 : MvPowerSeries σ K) 1 d := by
  intro e _
  simp only [mvWeightedValue, MvPowerSeries.coeff_one]
  split_ifs with h
  · simp [h, monomialWeight_zero]
  · simp

theorem weightedCoeffBoundedUpToDegree_pow {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) (n : ℕ) : WeightedCoeffBoundedUpToDegree v w (f ^ n) (B ^ n) d := by
  induction n with
  | zero => simpa using weightedCoeffBoundedUpToDegree_one w d
  | succ n ih => rw [pow_succ, pow_succ]; exact weightedCoeffBoundedUpToDegree_mul ih hf

theorem finsuppProd_pow_eq_prod_support {τ' : Type*} (a : τ' → MvPowerSeries σ K) (D : τ' →₀ ℕ) :
    (D.prod fun s e => a s ^ e) = ∏ s ∈ D.support, a s ^ D s := rfl

theorem hasOrderAtLeast_degree_finsuppProd_pow {τ' : Type*} (a : τ' → MvPowerSeries σ K) (ha : ∀ s, HasOrderAtLeast 1 (a s))
    (D : τ' →₀ ℕ) : HasOrderAtLeast D.degree (D.prod fun s e => a s ^ e) := by
  classical
  rw [finsuppProd_pow_eq_prod_support, Finsupp.degree_apply]
  induction D.support using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero_left (1 : MvPowerSeries σ K)
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact hasOrderAtLeast_mul (hasOrderAtLeast_pow (ha x) _) ih

theorem weightedCoeffBoundedUpToDegree_finsuppProd_pow {τ' : Type*} {w : σ → ℝ≥0} (a : τ' → MvPowerSeries σ K) (w' : τ' → ℝ≥0)
    {d : ℕ} (ha : ∀ s, WeightedCoeffBoundedUpToDegree v w (a s) (w' s) d) (D : τ' →₀ ℕ) :
    WeightedCoeffBoundedUpToDegree v w (D.prod fun s e => a s ^ e) (monomialWeight w' D) d := by
  classical
  rw [finsuppProd_pow_eq_prod_support, monomialWeight]
  show WeightedCoeffBoundedUpToDegree v w (∏ s ∈ D.support, a s ^ D s) (∏ s ∈ D.support, w' s ^ D s) d
  induction D.support using Finset.induction_on with
  | empty => simpa using weightedCoeffBoundedUpToDegree_one (v := v) w d
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact weightedCoeffBoundedUpToDegree_mul (weightedCoeffBoundedUpToDegree_pow (ha x) _) ih

theorem weightedCoeffBoundedUpToDegree_subst {τ' : Type*} {w : σ → ℝ≥0} (a : τ' → MvPowerSeries σ K)
    (ha : MvPowerSeries.HasSubst a) (ha1 : ∀ s, HasOrderAtLeast 1 (a s)) (w' : τ' → ℝ≥0) {d : ℕ}
    (hab : ∀ s, WeightedCoeffBoundedUpToDegree v w (a s) (w' s) d) (F : MvPowerSeries τ' K) (B : ℝ≥0)
    (hF : ∀ D : τ' →₀ ℕ, D.degree ≤ d → mvWeightedValue v w' F D ≤ B) :
    WeightedCoeffBoundedUpToDegree v w (MvPowerSeries.subst a F) B d := by
  intro e he
  rw [mvWeightedValue, MvPowerSeries.coeff_subst ha, finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite ha F e)]
  refine valuation_sum_mul_le _ _ _ _ (fun D _ => ?_)
  rw [smul_eq_mul, map_mul, mul_assoc]
  by_cases hD : e.degree < D.degree
  · rw [hasOrderAtLeast_degree_finsuppProd_pow a ha1 D e hD]; simp
  · have h1 := weightedCoeffBoundedUpToDegree_finsuppProd_pow a w' hab D e he
    rw [mvWeightedValue] at h1
    calc v (MvPowerSeries.coeff D F) * (v (MvPowerSeries.coeff e (D.prod fun s e => a s ^ e)) * monomialWeight w e)
        ≤ v (MvPowerSeries.coeff D F) * monomialWeight w' D := mul_le_mul_of_nonneg_left h1 zero_le
      _ ≤ B := hF D (by omega)

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
