import Desingularization.CompleteValuedFields.ShearTransform

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem exists_isAdditiveRelation_map_shear_degree_lt {n : ℕ} (A : AddSubgroup (Fin n → κ)) (χ : Fin n → κ[X]) (hχ : IsAdditiveRelation A χ)
    {i j : Fin n} (hij : i ≠ j) (hi : χ i ≠ 0) (hj : χ j ≠ 0)
    (hle : (χ j).natDegree ≤ (χ i).natDegree) :
    ∃ (γ : κ) (e : ℕ) (χ' : Fin n → κ[X]), IsAdditiveRelation (A.map (shear p i j γ e)) χ' ∧
      ∑ k, (χ' k).natDegree < ∑ k, (χ k).natDegree := by
  have hp : p.Prime := Fact.out
  obtain ⟨d1, hd1⟩ := exists_natDegree_eq_pow_of_isAdditive p (hχ.1 i) hi
  obtain ⟨d2, hd2⟩ := exists_natDegree_eq_pow_of_isAdditive p (hχ.1 j) hj
  have hd : d2 ≤ d1 := by
    rw [hd1, hd2] at hle
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  set e := d1 - d2
  set a1 := (χ i).leadingCoeff
  set a2 := (χ j).leadingCoeff
  have ha1 : a1 ≠ 0 := leadingCoeff_ne_zero.mpr hi
  have ha2 : a2 ≠ 0 := leadingCoeff_ne_zero.mpr hj
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (-a1 / a2) (pow_pos hp.pos d2)
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_pos hp.pos d2).ne'] at hγ
    rcases div_eq_zero_iff.mp hγ.symm with h | h
    · exact ha1 (neg_eq_zero.mp h)
    · exact ha2 h
  set L : κ[X] := C γ * X ^ (p ^ e)
  set Q := (χ j).comp L
  have hLdeg : L.natDegree = p ^ e := natDegree_C_mul_X_pow _ _ hγ0
  have hQdeg : Q.natDegree = p ^ d1 := by
    rw [natDegree_comp, hLdeg, hd2, ← pow_add]; congr 1; omega
  have hQlc : Q.leadingCoeff = -a1 := by
    rw [leadingCoeff_comp (by rw [hLdeg]; exact (pow_pos hp.pos e).ne'), hd2]
    simp only [L, leadingCoeff_C_mul_X_pow]
    rw [hγ]; field_simp; try rfl
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h] at hQlc; simp at hQlc; exact ha1 hQlc
  set χ' : Fin n → κ[X] := fun k => χ k + if k = i then Q else 0
  have hlt : (χ i + Q).natDegree < (χ i).natDegree := by
    have hdeg : (χ i).degree = (-Q).degree := by
      rw [degree_neg, degree_eq_natDegree hi, degree_eq_natDegree hQ0, hd1, hQdeg]
    have hlc : (χ i).leadingCoeff = (-Q).leadingCoeff := by
      rw [leadingCoeff_neg, hQlc, neg_neg]
    have h3 := degree_sub_lt hdeg hi hlc
    rw [sub_neg_eq_add] at h3
    by_cases h0 : χ i + Q = 0
    · rw [h0, natDegree_zero, hd1]; exact pow_pos hp.pos d1
    · exact natDegree_lt_natDegree h0 h3
  refine ⟨γ, e, χ', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    simp only [χ']
    split_ifs
    · exact (hχ.1 k).add ((hχ.1 j).comp (isAdditive_C_mul_X_pow_char_pow p γ e))
    · simpa using hχ.1 k
  · intro h
    have := congrFun h j
    simp only [χ', if_neg hij.symm, add_zero, Pi.zero_apply] at this
    exact hj this
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hx'
    simp only [χ', eval_add, Finset.sum_add_distrib, shear_apply]
    have hQx : ∀ k, (if k = i then Q else 0).eval
        (if k = j then x j - γ * x i ^ (p ^ e) else x k) =
        if k = i then (χ j).eval (γ * x i ^ (p ^ e)) else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [hij, Q, L, eval_comp]
      · simp [hk]
    have hχx : ∀ k, (χ k).eval (if k = j then x j - γ * x i ^ (p ^ e) else x k) =
        (χ k).eval (x k) - if k = j then (χ j).eval (γ * x i ^ (p ^ e)) else 0 := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [(hχ.1 k).eval_sub]
      · simp [hk]
    simp only [hQx, hχx, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      hχ.2.2 x hx]
    ring
  · apply Finset.sum_lt_sum
    · intro k _
      simp only [χ']
      split_ifs with hk
      · subst hk; exact hlt.le
      · simp
    · exact ⟨i, Finset.mem_univ _, by simp only [χ', if_true]; exact hlt⟩

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves
