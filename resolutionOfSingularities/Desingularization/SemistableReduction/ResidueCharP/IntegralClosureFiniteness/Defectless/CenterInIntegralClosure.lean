import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.IntegralityCriterion

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation

variable {K : Type*} [Field K]

def centerInIntegralClosure (O : Subring K) (V : ValuationSubring K) (hV : Dominates O V) : Ideal (integralClosure O K) where
  carrier := {y | V.valuation (y : K) < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ha hb)
  zero_mem' := by
    show V.valuation ((0 : integralClosure O K) : K) < 1
    simp
  smul_mem' := fun c y hy => by
    show V.valuation ((c * y : integralClosure O K) : K) < 1
    rw [MulMemClass.coe_mul, map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le hy ((V.valuation_le_one_iff _).mpr (mem_valuationSubring_of_isIntegral O V hV.1 c.2))

theorem centerInIntegralClosure_isPrime {O : Subring K} {V : ValuationSubring K} (hV : Dominates O V) : (centerInIntegralClosure O V hV).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h0 : (1 : integralClosure O K) ∈ centerInIntegralClosure O V hV := h ▸ Submodule.mem_top
    have h1 : V.valuation ((1 : integralClosure O K) : K) < 1 := h0
    simp at h1
  · intro x y hxy
    by_contra hcon
    push_neg at hcon
    have hx : 1 ≤ V.valuation (x : K) := not_lt.mp hcon.1
    have hy : 1 ≤ V.valuation (y : K) := not_lt.mp hcon.2
    have h1 : V.valuation ((x * y : integralClosure O K) : K) < 1 := hxy
    rw [MulMemClass.coe_mul, map_mul] at h1
    exact absurd (one_le_mul hx hy) (not_le.mpr h1)

theorem centerInIntegralClosure_isMaximal {O : Subring K} {V : ValuationSubring K} (hV : Dominates O V) : (centerInIntegralClosure O V hV).IsMaximal := by
  haveI := centerInIntegralClosure_isPrime hV
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O)
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : V.valuation ((1 : O) : K) < 1 := h
    simp at h1
  · intro J a _ ha haJ
    have hnot : ¬ V.valuation (a : K) < 1 := fun h => ha h
    have hU : IsUnitIn O (a : K) := by_contra fun h => hnot (valuation_lt_one_of_not_isUnitIn hV a.2 h)
    have h1 : (1 : O) = ⟨(a : K)⁻¹, hU.2.1⟩ * a := Subtype.ext (by simp [inv_mul_cancel₀ hU.2.2])
    rw [h1]
    exact J.mul_mem_left _ haJ

theorem le_of_centerInIntegralClosure_eq {O : Subring K} {N : ℕ} (hN : HasUnitLinearRelation O N) {V V' : ValuationSubring K} (hV : Dominates O V) (hV' : Dominates O V')
    (h : centerInIntegralClosure O V hV = centerInIntegralClosure O V' hV') : V ≤ V' := by
  intro x hx
  obtain ⟨b, hb, hxb, hνb⟩ := exists_isIntegral_denominator_of_mem hN hV hx
  have hb' : ¬ V'.valuation b < 1 := by
    intro hlt
    have h1 : (⟨b, hb⟩ : integralClosure O K) ∈ centerInIntegralClosure O V' hV' := hlt
    rw [← h] at h1
    have h2 : V.valuation b < 1 := h1
    rw [hνb] at h2
    exact lt_irrefl _ h2
  have h1 : V'.valuation (x * b) ≤ 1 := (V'.valuation_le_one_iff _).mpr (mem_valuationSubring_of_isIntegral O V' hV'.1 hxb)
  rw [← V'.valuation_le_one_iff]
  by_contra hcon
  push_neg at hcon
  rw [map_mul] at h1
  exact absurd h1 (not_le.mpr (lt_of_lt_of_le hcon (le_mul_of_one_le_right' (not_lt.mp hb'))))

theorem finite_setOf_dominates {O : Subring K} {N : ℕ} (hN : HasUnitLinearRelation O N) : {V : ValuationSubring K | Dominates O V}.Finite := by
  classical
  by_contra hinf
  have hinf' : ({V : ValuationSubring K | Dominates O V}).Infinite := hinf
  let f := hinf'.natEmbedding
  let W : Fin (N + 1) → ValuationSubring K := fun i => (f i).1
  have hW : ∀ i, Dominates O (W i) := fun i => (f i).2
  have hinj : Function.Injective W := fun i j h => Fin.ext (f.injective (Subtype.ext h))
  have hcop : Pairwise (Function.onFun IsCoprime (fun i => centerInIntegralClosure O (W i) (hW i))) := by
    intro i j hij
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    apply Ideal.IsMaximal.coprime_of_ne (centerInIntegralClosure_isMaximal _) (centerInIntegralClosure_isMaximal _)
    intro h
    exact hij (hinj (le_antisymm (le_of_centerInIntegralClosure_eq hN _ _ h) (le_of_centerInIntegralClosure_eq hN _ _ h.symm)))
  have hex : ∀ i : Fin (N + 1), ∃ r : integralClosure O K,
      ∀ k, r - (if k = i then 1 else 0) ∈ centerInIntegralClosure O (W k) (hW k) :=
    fun i => Ideal.exists_forall_sub_mem_ideal hcop _
  choose e he using hex
  obtain ⟨a, haO, ⟨j, hj⟩, hs⟩ := hN (fun i => (e i : K))
  have h1 : (W j).valuation (e j : K) = 1 := by
    have h0 := he j j
    rw [if_pos rfl] at h0
    have h2 : (W j).valuation ((e j : K) - 1) < 1 := h0
    have h3 : (e j : K) = ((e j : K) - 1) + 1 := by ring
    rw [h3, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h2), map_one]
  have h2 : ∀ i, i ≠ j → (W j).valuation (e i : K) < 1 := by
    intro i hi
    have h0 := he i j
    rw [if_neg (Ne.symm hi), sub_zero] at h0
    exact h0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h3 : (W j).valuation (∑ i ∈ Finset.univ.erase j, a i * (e i : K)) < 1 :=
    Valuation.map_sum_lt _ one_ne_zero (fun i hi => by
      rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le (h2 i (Finset.ne_of_mem_erase hi)) (valuation_le_one_of_mem (hW j) (haO i)))
  have h4 : (W j).valuation (a j * (e j : K)) = 1 := by rw [map_mul, valuation_eq_one_of_isUnitIn (hW j) hj, h1, one_mul]
  have h5 := Valuation.map_add_eq_of_lt_left (W j).valuation (h4.symm ▸ h3)
  rw [hs, map_zero, h4] at h5
  exact zero_ne_one h5

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation
