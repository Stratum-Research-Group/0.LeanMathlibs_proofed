import Desingularization.SemistableReduction.StableCharts.MonomialListEvaluation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) {R : Subalgebra k Ω}

theorem valuation_evalMonomial_pos {r : ℕ} (x : Fin r → R) (hx0 : ∀ i, (x i : Ω) ≠ 0) (α : Fin r → ℕ) :
    0 < w ((evalMonomial x α : R) : Ω) := by
  rw [coe_evalMonomial, evalMonomial, map_prod]
  exact Finset.prod_pos fun i _ => by
    rw [map_pow]; exact pow_pos ((Valuation.pos_iff w).2 (hx0 i)) _

theorem valuation_evalMonomial_le_pow {r : ℕ} (x : Fin r → R) (hx1 : ∀ i, w (x i : Ω) ≤ 1) (α : Fin r → ℕ) (i : Fin r) :
    w ((evalMonomial x α : R) : Ω) ≤ w (x i : Ω) ^ α i := by
  classical
  rw [coe_evalMonomial, evalMonomial, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_pow]
  refine mul_le_of_le_one_right' (Finset.prod_le_one₀ (fun _ _ => zero_le) fun j _ => ?_)
  rw [map_pow]; exact pow_le_one₀ zero_le (hx1 j)

theorem finite_setOf_le_valuation_evalMonomial {r : ℕ} (x : Fin r → R) (hx1 : ∀ i, w (x i : Ω) < 1) {c : ℝ≥0} (hc : 0 < c) :
    {α : Fin r → ℕ | c ≤ w ((evalMonomial x α : R) : Ω)}.Finite := by
  have hN : ∀ i, ∃ N : ℕ, w (x i : Ω) ^ N < c := fun i => exists_pow_lt_of_lt_one hc (hx1 i)
  choose N hN using hN
  refine (Set.Finite.pi (t := fun i => Set.Iio (N i)) fun i => Set.finite_Iio _).subset ?_
  intro α hα
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_const]
  intro i
  by_contra hle
  push Not at hle
  have := (valuation_evalMonomial_le_pow w x (fun i => (hx1 i).le) α i).trans (pow_le_pow_right_of_le_one' (hx1 i).le hle)
  exact absurd (lt_of_le_of_lt (le_trans hα this) (hN i)) (lt_irrefl _)

theorem exists_eq_mul_evalMonomial_add_listEval (hR1 : ∀ f : R, w (f : Ω) ≤ 1) {r : ℕ} (x : Fin r → R) (hx0 : ∀ i, (x i : Ω) ≠ 0)
    (hx1 : ∀ i, w (x i : Ω) < 1)
    (hxi : ∀ a b : Fin r → ℕ, w ((evalMonomial x a : R) : Ω) = w ((evalMonomial x b : R) : Ω) → a = b)
    (g : R) (hg : (g : Ω) ≠ 0) :
    ∃ (α₀ : Fin r → ℕ) (h : R) (L : List ((Fin r → ℕ) × R)), h ∉ Ideal.span (Set.range x) ∧
      (∀ p ∈ L, w ((evalMonomial x p.1 : R) : Ω) < w ((evalMonomial x α₀ : R) : Ω)) ∧ g = h * evalMonomial x α₀ + listEval L x := by
  classical
  have hg0 : 0 < w (g : Ω) := (Valuation.pos_iff w).2 hg
  set T : Set ℝ≥0 := {t | ∃ L : List ((Fin r → ℕ) × R), g = listEval L x ∧ t = listMaxNorm w L x}
  have hTpos : ∀ L : List ((Fin r → ℕ) × R), g = listEval L x → w (g : Ω) ≤ listMaxNorm w L x := fun L hL => by
    rw [hL]; exact valuation_listEval_le w x hR1 L
  have hTfin : T.Finite := by
    refine ((finite_setOf_le_valuation_evalMonomial w x hx1 hg0).image fun α => w ((evalMonomial x α : R) : Ω)).subset ?_
    rintro t ⟨L, hL, rfl⟩
    obtain ⟨p, -, e⟩ := exists_mem_listMaxNorm_eq w x L (lt_of_lt_of_le hg0 (hTpos L hL))
    exact ⟨p.1, by rw [Set.mem_ofPred_eq, ← e]; exact hTpos L hL, e.symm⟩
  have hTne : T.Nonempty := ⟨_, [(0, g)], by simp [listEval, evalMonomial], rfl⟩
  obtain ⟨t, ⟨L, hL, rfl⟩, hmin⟩ := Set.exists_min_image T id hTfin hTne
  have htpos : 0 < listMaxNorm w L x := lt_of_lt_of_le hg0 (hTpos L hL)
  obtain ⟨p₀, -, e₀⟩ := exists_mem_listMaxNorm_eq w x L htpos
  set α₀ := p₀.1
  refine ⟨α₀, ((L.filter fun p => p.1 = α₀).map (·.2)).sum, L.filter fun p => ¬ p.1 = α₀, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
    set L' := (L.filter fun p => ¬ p.1 = α₀) ++ (List.finRange r).map fun i => (α₀ + Pi.single i 1, b i)
    have hL' : g = listEval L' x := by
      rw [hL, listEval_eq_mul_evalMonomial_add_filter_ne x L α₀, ← hb]
      simp only [L', listEval, List.map_append, List.sum_append, List.map_map]
      rw [add_comm]
      congr 1
      rw [Finset.sum_mul]
      simp only [Function.comp_def, evalMonomial_add_single]
      rw [← List.sum_ofFn]
      simp [List.ofFn_eq_map, mul_comm, mul_left_comm]
      congr 1; exact List.map_congr_left fun i _ => by ring
    have hlt : listMaxNorm w L' x < listMaxNorm w L x := by
      refine listMaxNorm_lt w x htpos L' fun p hp => ?_
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨hpL, hne⟩ := List.mem_filter.1 hp
        refine lt_of_le_of_ne (le_listMaxNorm_of_mem w x L p hpL) fun heq => ?_
        rw [e₀] at heq
        exact (of_decide_eq_true hne) (hxi _ _ heq)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
        rw [e₀, evalMonomial_add_single]
        push_cast
        rw [map_mul]
        exact mul_lt_of_lt_one_right (valuation_evalMonomial_pos w x hx0 _) (hx1 i)
    exact absurd (hmin _ ⟨L', hL', rfl⟩) (not_le.2 hlt)
  · intro p hp
    obtain ⟨hpL, hne⟩ := List.mem_filter.1 hp
    refine lt_of_le_of_ne ((le_listMaxNorm_of_mem w x L p hpL).trans e₀.le) fun heq => ?_
    exact (of_decide_eq_true hne) (hxi _ _ heq)
  · rw [hL, listEval_eq_mul_evalMonomial_add_filter_ne x L α₀]

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
