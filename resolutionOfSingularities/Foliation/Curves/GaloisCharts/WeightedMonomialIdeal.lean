import Foliation.Curves.GaloisCharts.WeightedOrderStatements

namespace Foliation.Curves.GaloisCharts

open IsLocalRing MvPolynomial

variable {O : Type*} [CommRing O] {n : ℕ} (x : Fin n → O) (w : Fin n → ℕ)

abbrev paramMonomial (α : Fin n →₀ ℕ) : O := α.prod (fun i e => x i ^ e)

theorem paramMonomial_mem_weightedIdeal {a : ℕ} {α : Fin n →₀ ℕ} (h : a ≤ Finsupp.weight w α) : paramMonomial x α ∈ weightedIdeal x w a :=
  Ideal.subset_span ⟨α, h, rfl⟩

theorem paramMonomial_add (α β : Fin n →₀ ℕ) : paramMonomial x (α + β) = paramMonomial x α * paramMonomial x β :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem paramMonomial_single (i : Fin n) (e : ℕ) : paramMonomial x (Finsupp.single i e) = x i ^ e :=
  Finsupp.prod_single_index (pow_zero _)

theorem weightedIdeal_antitone {a b : ℕ} (h : a ≤ b) : weightedIdeal x w b ≤ weightedIdeal x w a :=
  Ideal.span_mono (fun _ ⟨α, hα, e⟩ => ⟨α, le_trans h hα, e⟩)

theorem weightedIdeal_zero : weightedIdeal x w 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have : paramMonomial x (0 : Fin n →₀ ℕ) = 1 := Finsupp.prod_zero_index
  rw [← this]; exact paramMonomial_mem_weightedIdeal x w (by simp)

theorem weightedIdeal_mul_le (a b : ℕ) : weightedIdeal x w a * weightedIdeal x w b ≤ weightedIdeal x w (a + b) := by
  unfold weightedIdeal
  rw [Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
  show paramMonomial x α * paramMonomial x β ∈ _
  rw [← paramMonomial_add]
  exact paramMonomial_mem_weightedIdeal x w (by rw [map_add]; omega)

theorem mul_mem_weightedIdeal_add {a b : ℕ} {f g : O} (hf : f ∈ weightedIdeal x w a) (hg : g ∈ weightedIdeal x w b) : f * g ∈ weightedIdeal x w (a + b) :=
  weightedIdeal_mul_le x w a b (Ideal.mul_mem_mul hf hg)

theorem param_mem_weightedIdeal_weight (i : Fin n) : x i ∈ weightedIdeal x w (w i) := by
  have := paramMonomial_mem_weightedIdeal x w (a := w i) (α := Finsupp.single i 1) (by simp [Finsupp.weight_apply])
  rwa [paramMonomial_single, pow_one] at this

variable [IsLocalRing O]

theorem maximalIdeal_le_weightedIdeal_one (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i) :
    maximalIdeal O ≤ weightedIdeal x w 1 := by
  rw [← hspan, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact weightedIdeal_antitone x w (hw i) (param_mem_weightedIdeal_weight x w i)

theorem paramMonomial_mem_maximalIdeal (hspan : Ideal.span (Set.range x) = maximalIdeal O) {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    paramMonomial x α ∈ maximalIdeal O := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hα
  have hi' : i ∈ α.support := by simpa using hi
  have hxi : x i ∈ maximalIdeal O := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hd : x i ^ α i ∣ paramMonomial x α := Finset.dvd_prod_of_mem (fun j => x j ^ α j) hi'
  exact Ideal.mem_of_dvd _ hd (Ideal.pow_mem_of_mem _ hxi _ (Nat.pos_of_ne_zero (by simpa using hi)))

theorem weightedIdeal_one_le_maximalIdeal (hspan : Ideal.span (Set.range x) = maximalIdeal O) : weightedIdeal x w 1 ≤ maximalIdeal O := by
  unfold weightedIdeal
  rw [Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  refine paramMonomial_mem_maximalIdeal x hspan ?_
  rintro rfl
  simp at hα

theorem weightedIdeal_one_eq_maximalIdeal (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i) :
    weightedIdeal x w 1 = maximalIdeal O :=
  le_antisymm (weightedIdeal_one_le_maximalIdeal x w hspan) (maximalIdeal_le_weightedIdeal_one x w hspan hw)

theorem paramMonomial_mem_maximalIdeal_pow_degree (hspan : Ideal.span (Set.range x) = maximalIdeal O) (α : Fin n →₀ ℕ) :
    paramMonomial x α ∈ maximalIdeal O ^ (Finsupp.degree α) := by
  have hxi : ∀ i, x i ∈ maximalIdeal O := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have h1 : paramMonomial x α ∈ ∏ i ∈ α.support, maximalIdeal O ^ α i :=
    Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hxi i) _)
  rwa [Finset.prod_pow_eq_pow_sum] at h1

theorem weightedIdeal_le_maximalIdeal_pow (hspan : Ideal.span (Set.range x) = maximalIdeal O) (j : ℕ) :
    weightedIdeal x w ((1 + ∑ i, w i) * j) ≤ maximalIdeal O ^ j := by
  unfold weightedIdeal
  rw [Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  refine Ideal.pow_le_pow_right ?_ (paramMonomial_mem_maximalIdeal_pow_degree x hspan α)
  set W := 1 + ∑ i, w i
  have hle : Finsupp.weight w α ≤ W * Finsupp.degree α := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.mul_sum]
    unfold Finsupp.sum
    refine Finset.sum_le_sum (fun i _ => ?_)
    show α i • w i ≤ W * α i
    rw [smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hW : 0 < W := by omega
  have := le_trans hα hle
  exact le_of_mul_le_mul_left this hW

variable [IsNoetherianRing O]

theorem exists_not_mem_weightedIdeal (hspan : Ideal.span (Set.range x) = maximalIdeal O) {f : O} (hf : f ≠ 0) :
    ∃ a, f ∉ weightedIdeal x w a := by
  by_contra h
  push Not at h
  apply hf
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O) (Ideal.IsMaximal.ne_top inferInstance)
  have : f ∈ (⨅ i : ℕ, maximalIdeal O ^ i) := by
    rw [Submodule.mem_iInf]
    intro j
    exact weightedIdeal_le_maximalIdeal_pow x w hspan j (h _)
  rw [hK] at this
  simpa using this

end Foliation.Curves.GaloisCharts
