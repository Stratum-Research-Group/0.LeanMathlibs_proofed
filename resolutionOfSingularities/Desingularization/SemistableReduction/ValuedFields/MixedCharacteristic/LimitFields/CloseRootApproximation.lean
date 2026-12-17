import Mathlib
open IntermediateField Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem exists_close_root {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (G : Polynomial Ω) (hG : G.Monic) (x : Ω)
    (ε : ℝ≥0) (h : w (G.eval x) < ε ^ G.natDegree) : ∃ θ, G.eval θ = 0 ∧ w (x - θ) < ε := by
  by_contra hno
  have hall : ∀ θ ∈ G.roots, ε ≤ w (x - θ) := fun θ hθ =>
    not_lt.1 fun hlt => hno ⟨θ, (mem_roots hG.ne_zero).1 hθ, hlt⟩
  have hs := (IsAlgClosed.splits G).eq_prod_roots
  rw [hG.leadingCoeff, C_1, one_mul] at hs
  have h1 : w (G.eval x) = ((G.roots.map fun θ => w (x - θ))).prod := by
    conv_lhs => rw [hs]
    rw [eval_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun θ _ => ?_
    simp
  have h2 : ε ^ Multiset.card (G.roots.map fun θ => w (x - θ)) ≤ ((G.roots.map fun θ => w (x - θ))).prod :=
    Multiset.pow_card_le_prod (by
      intro t ht
      obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 ht
      exact hall θ hθ)
  rw [Multiset.card_map, ← (IsAlgClosed.splits G).natDegree_eq_card_roots, ← h1] at h2
  exact absurd h (not_lt.2 h2)

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_approx_monic {Fb KK : IntermediateField k Ω}
    (hdense : ∀ z ∈ KK, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ Fb, w (z - y) < ε) (g : KK[X]) (hg : g.Monic) {η : ℝ≥0} (hη : 0 < η) :
    ∃ G : Fb[X], G.Monic ∧ G.natDegree = g.natDegree ∧
      ∀ x : Ω, w (aeval x G - aeval x g) ≤ η * (max 1 (w x)) ^ g.natDegree := by
  choose f hf hfη using fun i : ℕ => hdense (g.coeff i) (g.coeff i).2 η hη
  set d := g.natDegree with hd
  set R : Polynomial Ω := ∑ i ∈ Finset.range d, C (f i - (g.coeff i : Ω)) * X ^ i with hR
  have hRc : ∀ m, R.coeff m = if m < d then f m - (g.coeff m : Ω) else 0 := by
    intro m
    rw [hR, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hgΩ : (g.map (algebraMap KK Ω)).Monic := hg.map _
  have hdeg : R.degree < (g.map (algebraMap KK Ω)).degree := by
    rw [degree_map, degree_eq_natDegree hg.ne_zero, ← hd, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hRc, if_neg (not_lt.2 hm)]
  have hmon : (g.map (algebraMap KK Ω) + R).Monic := hgΩ.add_of_left hdeg
  have hnat : (g.map (algebraMap KK Ω) + R).natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_map]
  have hlift : (g.map (algebraMap KK Ω) + R) ∈ lifts (algebraMap Fb Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro m
    rw [coeff_add, coeff_map, hRc]
    rcases lt_trichotomy m d with h | h | h
    · rw [if_pos h]
      exact ⟨⟨f m, hf m⟩, by
        show f m = _
        have : algebraMap KK Ω (g.coeff m) = (g.coeff m : Ω) := rfl
        rw [this]; ring⟩
    · rw [if_neg (by omega), h, hd, hg.coeff_natDegree]
      exact ⟨1, by simp⟩
    · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      exact ⟨0, by simp⟩
  obtain ⟨G, hGmap, hGnat, hGmon⟩ := lifts_and_natDegree_eq_and_monic hlift hmon
  refine ⟨G, hGmon, by rw [hGnat, hnat], fun x => ?_⟩
  have h1 : aeval x G = eval x (g.map (algebraMap KK Ω) + R) := by
    rw [← hGmap, eval_map_algebraMap]
  rw [h1, eval_add, eval_map_algebraMap, add_sub_cancel_left, hR, eval_finsetSum]
  refine w.map_sum_le fun i hi => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
  have h2 : w (f i - (g.coeff i : Ω)) ≤ η := by rw [Valuation.map_sub_swap]; exact (hfη i).le
  have h3 : w x ^ i ≤ (max 1 (w x)) ^ d :=
    (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_range.1 hi).le)
  exact mul_le_mul' h2 h3

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
