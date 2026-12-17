import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.IntegralSeparableSup
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem one_le_prod (s : Multiset ℝ≥0) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem roots_of_hensel_polynomial {D E : IntermediateField k Ω} [IsAlgClosed D] (hDE : D ≤ E)
    (h4 : ∀ a ∈ E, a ≠ 0 → ∃ c ∈ D, w (a - c) < w a) (p : ℕ) :
    ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a := by
  intro n hn a ha
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  by_cases ha0 : a = 0
  · exact ⟨0, E.zero_mem, by rw [ha0, map_zero, zero_pow hn0]⟩
  obtain ⟨c, hc, hac⟩ := h4 a ha ha0
  have hwc : w c = w a := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : D) (Nat.pos_of_ne_zero hn0)
  have hb' : (b : Ω) ^ n = c := by
    have := congrArg Subtype.val hb
    simpa using this
  exact ⟨b, hDE b.2, by rw [← map_pow, hb', hwc]⟩

theorem hensel_polynomial {D E : IntermediateField k Ω} [IsAlgClosed D] (hDE : D ≤ E)
    (h4 : ∀ a ∈ E, a ≠ 0 → ∃ c ∈ D, w (a - c) < w a) :
    ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1 := by
  intro G hG hc θ hθ _
  classical
  have hθ1 : w θ ≤ 1 := valuation_root_le_one hG (fun i => (hc i).2) hθ
  have happ : ∀ i, ∃ c : D, ((c : Ω) = G.coeff i ∨ G.coeff i ∉ D) ∧ w (G.coeff i - c) < 1 := by
    intro i
    by_cases hi : G.coeff i ∈ D
    · exact ⟨⟨_, hi⟩, Or.inl rfl, by simp⟩
    · have h0 : G.coeff i ≠ 0 := fun h => hi (h ▸ D.zero_mem)
      obtain ⟨c, hcD, hlt⟩ := h4 _ (hc i).1 h0
      exact ⟨⟨c, hcD⟩, Or.inr hi, lt_of_lt_of_le hlt (hc i).2⟩
  choose c hc1 hc2 using happ
  have hval : ∀ j, G.coeff j ∈ D → (c j : Ω) = G.coeff j :=
    fun j hj => (hc1 j).resolve_right (not_not.2 hj)
  let q : Polynomial D := ∑ i ∈ G.support, monomial i (c i)
  have hq : ∀ j, q.coeff j = c j := by
    intro j
    have hs : q.coeff j = if j ∈ G.support then c j else 0 := by
      simp only [q, finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
    rw [hs]
    split_ifs with hj
    · rfl
    · have h0 : G.coeff j = 0 := by simpa [mem_support_iff] using hj
      exact Subtype.ext (by simp [hval j (h0 ▸ D.zero_mem), h0])
  set n := G.natDegree with hn
  have hcn : c n = 1 := by
    have h1 : G.coeff n = 1 := hG.coeff_natDegree
    exact Subtype.ext (by simp [hval n (h1 ▸ D.one_mem), h1])
  have hcz : ∀ j, n < j → c j = 0 := by
    intro j hj
    have h0 : G.coeff j = 0 := coeff_eq_zero_of_natDegree_lt hj
    exact Subtype.ext (by simp [hval j (h0 ▸ D.zero_mem), h0])
  have hqdeg : q.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun j hj => by rw [hq, hcz j hj])
    (by rw [hq, hcn]; exact one_ne_zero)
  have hlc : q.leadingCoeff = 1 := by rw [leadingCoeff, hqdeg, hq, hcn]
  have hfac : q = (q.roots.map fun a => X - Polynomial.C a).prod := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q) IsAlgClosed.card_roots_eq_natDegree
    rw [hlc, map_one, one_mul] at this
    exact this.symm
  have heval : (q.map (algebraMap D Ω)).eval θ = (q.roots.map fun a : D => θ - (a : Ω)).prod := by
    conv_lhs => rw [hfac]
    simp [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map]
  have hsmall : w ((q.map (algebraMap D Ω)).eval θ) < 1 := by
    have hD : (q.map (algebraMap D Ω)).eval θ = (q.map (algebraMap D Ω) - G).eval θ := by
      rw [eval_sub, hθ, sub_zero]
    have hdeg : (q.map (algebraMap D Ω) - G).natDegree < n + 1 := by
      have h1 : (q.map (algebraMap D Ω)).natDegree ≤ n := by
        rw [natDegree_map]
        exact hqdeg.le
      exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le h1 le_rfl))
    rw [hD, eval_eq_sum_range' hdeg]
    apply Valuation.map_sum_lt w one_ne_zero
    intro i _
    rw [map_mul, map_pow, coeff_sub, coeff_map, hq]
    calc w (algebraMap D Ω (c i) - G.coeff i) * w θ ^ i
        ≤ w (algebraMap D Ω (c i) - G.coeff i) * 1 := by
          gcongr
          exact pow_le_one₀ (by positivity) hθ1
      _ < 1 := by
          rw [mul_one, Valuation.map_sub_swap]
          exact hc2 i
  rw [heval] at hsmall
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  apply absurd hsmall (not_lt.2 _)
  rw [map_multiset_prod]
  apply one_le_prod
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.1 ha
  exact hno _ (hDE b.2)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction
