import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.IntegralityCriterion

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation

theorem exists_ne_valuation_eq_of_sum_eq_zero {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ) {N : ℕ}
    (f : Fin (N + 1) → K) (hs : ∑ i, f i = 0) (j0 : Fin (N + 1)) (hj0 : f j0 ≠ 0) :
    ∃ i j, i ≠ j ∧ ν (f i) = ν (f j) ∧ f j ≠ 0 := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ν (f i)) ⟨j0, Finset.mem_univ _⟩
  have hfj : f j ≠ 0 := by
    intro h
    have h1 := hj j0 (Finset.mem_univ _)
    simp only [h, map_zero] at h1
    exact hj0 (ν.zero_iff.mp (le_antisymm h1 zero_le))
  by_contra hcon
  push Not at hcon
  have hlt : ∀ i ∈ Finset.univ.erase j, ν (f i) < ν (f j) := fun i hi =>
    lt_of_le_of_ne (hj i (Finset.mem_univ _)) (fun h => hfj (hcon i j (Finset.ne_of_mem_erase hi) h))
  have h1 := Valuation.map_sum_lt ν (ν.ne_zero_iff.mpr hfj) hlt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h2 : ∑ i ∈ Finset.univ.erase j, f i = - f j := by linear_combination hs
  rw [h2, Valuation.map_neg] at h1
  exact lt_irrefl _ h1

theorem exists_valuation_eq_valuation_algebraMap_of_mul_pow_eq {C K Γ : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) (x : K) (hx : x ≠ 0) (c c' : C) (i j : ℕ) (hij : i < j)
    (h : ν (algebraMap C K c) * ν x ^ i = ν (algebraMap C K c') * ν x ^ j) (hc' : ν (algebraMap C K c') ≠ 0) :
    ∃ γ : C, ν x = ν (algebraMap C K γ) := by
  obtain ⟨k, hk⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (c / c') (Nat.succ_pos k)
  refine ⟨γ, ?_⟩
  have hνx : ν x ≠ 0 := ν.ne_zero_iff.mpr hx
  have h1 : ν x ^ (k + 1) = ν (algebraMap C K γ) ^ (k + 1) := by
    rw [← map_pow ν (algebraMap C K γ), ← map_pow (algebraMap C K), hγ, map_div₀, map_div₀, eq_div_iff hc']
    rw [hk, pow_add] at h
    apply mul_right_cancel₀ (pow_ne_zero i hνx)
    rw [h]
    ac_rfl
  exact (pow_left_inj₀ zero_le zero_le (Nat.succ_ne_zero k)).mp h1

theorem exists_valuation_eq_valuation_algebraMap_of_linear_relation {C K Γ : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) {O : Subring K} {N : ℕ} (hN : HasUnitLinearRelation O N)
    (hcu : ∀ y ∈ O, ∃ c : C, ν y = ν (algebraMap C K c)) (x : K) : ∃ c : C, ν x = ν (algebraMap C K c) := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero, map_zero, map_zero]⟩
  obtain ⟨a, haO, ⟨j0, hj0⟩, hs⟩ := hN (fun i => x ^ (i : ℕ))
  obtain ⟨i, j, hij, hνij, hfj⟩ := exists_ne_valuation_eq_of_sum_eq_zero ν (fun i => a i * x ^ (i : ℕ)) hs j0
    (mul_ne_zero hj0.2.2 (pow_ne_zero _ hx))
  obtain ⟨ci, hci⟩ := hcu (a i) (haO i)
  obtain ⟨cj, hcj⟩ := hcu (a j) (haO j)
  have hfj' : ν (a j * x ^ (j : ℕ)) ≠ 0 := ν.ne_zero_iff.mpr hfj
  have hfi' : ν (a i * x ^ (i : ℕ)) ≠ 0 := by
    have h0 : ν (a i * x ^ (i : ℕ)) = ν (a j * x ^ (j : ℕ)) := hνij
    rw [h0]; exact hfj'
  have hE : ν (algebraMap C K ci) * ν x ^ (i : ℕ) = ν (algebraMap C K cj) * ν x ^ (j : ℕ) := by
    have h0 : ν (a i * x ^ (i : ℕ)) = ν (a j * x ^ (j : ℕ)) := hνij
    rw [map_mul, map_mul, map_pow, map_pow, hci, hcj] at h0
    exact h0
  rw [map_mul, hcj] at hfj'
  rw [map_mul, hci] at hfi'
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with hlt | hlt
  · exact exists_valuation_eq_valuation_algebraMap_of_mul_pow_eq ν x hx ci cj i j hlt hE (left_ne_zero_of_mul hfj')
  · exact exists_valuation_eq_valuation_algebraMap_of_mul_pow_eq ν x hx cj ci j i hlt hE.symm (left_ne_zero_of_mul hfi')

theorem exists_nnreal_valuation_extending_of_forall_eq_const {C K Γ : Type*} [Field C] [Field K] [Algebra C K] (vC : Valuation C ℝ≥0)
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ)
    (h1 : ∀ c c' : C, ν (algebraMap C K c) ≤ ν (algebraMap C K c') ↔ vC c ≤ vC c')
    (h2 : ∀ x, ∃ c : C, ν x = ν (algebraMap C K c)) :
    ∃ w : Valuation K ℝ≥0, (∀ c, w (algebraMap C K c) = vC c) ∧ ∀ x y, w x ≤ w y ↔ ν x ≤ ν y := by
  choose γ hγ using h2
  have heq : ∀ c c' : C, ν (algebraMap C K c) = ν (algebraMap C K c') → vC c = vC c' :=
    fun c c' h => le_antisymm ((h1 c c').mp h.le) ((h1 c' c).mp h.ge)
  let w : Valuation K ℝ≥0 :=
    { toFun := fun x => vC (γ x)
      map_zero' := by
        have h0 := heq (γ 0) 0 (by rw [← hγ]; simp)
        rw [h0, map_zero]
      map_one' := by
        have h0 := heq (γ 1) 1 (by rw [← hγ]; simp)
        rw [h0, map_one]
      map_mul' := fun x y => by
        have h0 := heq (γ (x * y)) (γ x * γ y) (by
          rw [← hγ, map_mul (algebraMap C K), map_mul, map_mul, ← hγ, ← hγ])
        rw [h0, map_mul]
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (ν.map_add x y) with h | h
        · exact le_max_of_le_left ((h1 _ _).mp (by rw [← hγ, ← hγ]; exact h))
        · exact le_max_of_le_right ((h1 _ _).mp (by rw [← hγ, ← hγ]; exact h)) }
  refine ⟨w, fun c => heq _ _ (hγ _).symm, fun x y => ?_⟩
  show vC (γ x) ≤ vC (γ y) ↔ _
  rw [← h1, ← hγ, ← hγ]

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation
