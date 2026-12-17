import Mathlib

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

noncomputable def valuationAbsoluteValue {K : Type u} [Field K] (w : Valuation K ℝ≥0) : AbsoluteValue K ℝ where
  toFun x := ((w x : ℝ≥0) : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have h := w.map_add x y
    have h2 : w (x + y) ≤ w x + w y :=
      h.trans (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
    exact_mod_cast h2

theorem valuationAbsoluteValue_apply {K : Type u} [Field K] (w : Valuation K ℝ≥0) (x : K) :
    valuationAbsoluteValue w x = ((w x : ℝ≥0) : ℝ) := rfl

theorem not_isEquiv_valuationAbsoluteValue_of_ne {K : Type u} [Field K] (w w' : Valuation K ℝ≥0) (t : K) (h0 : w t ≠ 0) (h1 : w t < 1)
    (ht : w t = w' t) (hne : w ≠ w') : ¬ (valuationAbsoluteValue w).IsEquiv (valuationAbsoluteValue w') := by
  intro heq
  obtain ⟨c, hc, h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 heq
  have e1 := congrFun h t
  simp only [valuationAbsoluteValue_apply] at e1
  rw [← ht] at e1
  have hpos : (0 : ℝ) < ((w t : ℝ≥0) : ℝ) := by
    have : 0 < w t := pos_iff_ne_zero.2 h0
    exact_mod_cast this
  have hlt : ((w t : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h1
  have hc1 : c = 1 := by
    have e2 : ((w t : ℝ≥0) : ℝ) ^ c = ((w t : ℝ≥0) : ℝ) ^ (1 : ℝ) := by rw [e1, Real.rpow_one]
    exact (Real.rpow_right_inj hpos hlt.ne).1 e2
  subst hc1
  apply hne
  ext x
  have e3 := congrFun h x
  simp only [valuationAbsoluteValue_apply, Real.rpow_one] at e3
  exact_mod_cast e3

theorem finite_of_eq_on_algebraMap_of_finiteDimensional {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (S : Set (Valuation K ℝ≥0))
    (hag : ∀ w ∈ S, ∀ w' ∈ S, ∀ c : F, w (algebraMap F K c) = w' (algebraMap F K c))
    (t : F) (ht : ∀ w ∈ S, w (algebraMap F K t) ≠ 0 ∧ w (algebraMap F K t) < 1) : S.Finite := by
  classical
  by_contra hinf
  obtain ⟨T, hTS, hcard⟩ := (show S.Infinite from hinf).exists_subset_card_eq (Module.finrank F K + 1)
  have hS : ∀ i : T, i.1 ∈ S := fun i => hTS i.2
  let vv : T → AbsoluteValue K ℝ := fun i => valuationAbsoluteValue i.1
  have hnt : ∀ i, (vv i).IsNontrivial := fun i => by
    refine ⟨algebraMap F K t, fun h => (ht i.1 (hS i)).1 (by rw [h, map_zero]), fun h => ?_⟩
    have h2 : ((i.1 (algebraMap F K t) : ℝ≥0) : ℝ) = 1 := h
    have h3 : i.1 (algebraMap F K t) = 1 := by exact_mod_cast h2
    exact (ht i.1 (hS i)).2.ne h3
  have hpw : Pairwise fun i j => ¬ (vv i).IsEquiv (vv j) := fun i j hij =>
    not_isEquiv_valuationAbsoluteValue_of_ne i.1 j.1 (algebraMap F K t) (ht i.1 (hS i)).1 (ht i.1 (hS i)).2
      (hag _ (hS i) _ (hS j) t) (fun h => hij (Subtype.ext h))
  choose a ha using AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv hnt hpw
  have ha1 : ∀ i : T, 1 < i.1 (a i) := fun i => by
    have h := (ha i).1
    have h2 : (1 : ℝ) < ((i.1 (a i) : ℝ≥0) : ℝ) := h
    exact_mod_cast h2
  have ha2 : ∀ i j : T, j ≠ i → j.1 (a i) < 1 := fun i j hj => by
    have h := (ha i).2 j hj
    have h2 : ((j.1 (a i) : ℝ≥0) : ℝ) < 1 := h
    exact_mod_cast h2
  let y : T → K := fun i => a i / (1 + a i)
  have hy1 : ∀ i : T, i.1 (y i) = 1 := fun i => by
    have h : i.1 (1 + a i) = i.1 (a i) :=
      Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact ha1 i)
    have hne : i.1 (a i) ≠ 0 := (lt_trans zero_lt_one (ha1 i)).ne'
    simp only [y, map_div₀, h]
    exact div_self hne
  have hy2 : ∀ i j : T, j ≠ i → j.1 (y i) < 1 := fun i j hj => by
    have h : j.1 (1 + a i) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact ha2 i j hj), map_one]
    simp only [y, map_div₀, h, div_one]
    exact ha2 i j hj
  have hli : LinearIndependent F y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨i₁, hi₁⟩ := hne
    have : Nonempty T := ⟨i₁⟩
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j : T => i₁.1 (algebraMap F K (c j)))
    have hci : c i ≠ 0 := by
      intro h0
      have h := hi i₁
      rw [h0, map_zero, map_zero] at h
      have h2 : i₁.1 (algebraMap F K (c i₁)) = 0 := le_antisymm h zero_le
      rw [map_eq_zero, map_eq_zero] at h2
      exact hi₁ h2
    have hpos : 0 < i.1 (algebraMap F K (c i)) := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero, map_eq_zero]; exact hci
    have hmax : ∀ j : T, i.1 (algebraMap F K (c j)) ≤ i.1 (algebraMap F K (c i)) := fun j => by
      rw [hag _ (hS i) _ (hS i₁) (c j), hag _ (hS i) _ (hS i₁) (c i)]; exact hi j
    have hsplit : c i • y i = - ∑ j ∈ Finset.univ.erase i, c j • y j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ (fun j => c j • y j) (Finset.mem_univ i)]; exact hc
    have hl : i.1 (c i • y i) = i.1 (algebraMap F K (c i)) := by
      rw [Algebra.smul_def, map_mul, hy1, mul_one]
    have hr : i.1 (∑ j ∈ Finset.univ.erase i, c j • y j) < i.1 (algebraMap F K (c i)) := by
      refine Valuation.map_sum_lt _ hpos.ne' fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      rw [Algebra.smul_def, map_mul]
      by_cases hcj : c j = 0
      · rw [hcj, map_zero, map_zero, zero_mul]; exact hpos
      · have hp : 0 < i.1 (algebraMap F K (c j)) := by
          rw [pos_iff_ne_zero, Ne, map_eq_zero, map_eq_zero]; exact hcj
        calc i.1 (algebraMap F K (c j)) * i.1 (y j) < i.1 (algebraMap F K (c j)) * 1 :=
              mul_lt_mul_of_pos_left (hy2 j i hji.symm) hp
          _ ≤ i.1 (algebraMap F K (c i)) := by rw [mul_one]; exact hmax j
    rw [hsplit, Valuation.map_neg] at hl
    exact hr.ne hl
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at h
  omega

end Desingularization.SemistableReduction.LevelSubrings
