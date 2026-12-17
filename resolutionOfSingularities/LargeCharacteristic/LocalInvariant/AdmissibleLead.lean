import LargeCharacteristic.CentreIdealFacts
import Mathlib.Algebra.Order.Antidiag.Finsupp

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {n : ℕ} {κ : Type*} [Field κ]

def admissibleLeadOnes (w : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j => w j = 1

def admissibleLeadExponents (w : Fin n → ℝ) (l : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.finsuppAntidiag (admissibleLeadOnes w) l

def admissibleLeadSum (w : Fin n → ℝ) (l : ℕ) (h : MvPowerSeries (Fin n) κ) :
    MvPowerSeries (Fin n) κ :=
  ∑ d ∈ admissibleLeadExponents w l, monomial d (coeff d h)

def admissibleLeadEval {K : Type*} [Field K] (ι : κ →+* K) (c : Fin n → K) (w : Fin n → ℝ)
    (l : ℕ) (h : MvPowerSeries (Fin n) κ) : K :=
  ∑ d ∈ admissibleLeadExponents w l, ι (coeff d h) * d.prod fun j e => c j ^ e

def admissibleLeadRest (w : Fin n → ℝ) (l : ℕ) : Set (Fin n →₀ ℕ) :=
  {d | (l : ℝ) ≤ exponentWeight w d ∧ d ∉ admissibleLeadExponents w l}

theorem admissibleLead_coeff_sum (w : Fin n → ℝ) (l : ℕ) (h : MvPowerSeries (Fin n) κ)
    (d : Fin n →₀ ℕ) :
    coeff d (admissibleLeadSum w l h) = if d ∈ admissibleLeadExponents w l then coeff d h else 0 := by
  classical
  simp only [admissibleLeadSum, map_sum, coeff_monomial]
  rw [Finset.sum_ite_eq]

private theorem admissibleLead_weight_of_support (w : Fin n → ℝ) (d : Fin n →₀ ℕ)
    (hd : ∀ j, d j ≠ 0 → w j = 1) : exponentWeight w d = ∑ j, (d j : ℝ) := by
  unfold exponentWeight
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : d j = 0
  · simp [h]
  · rw [hd j h, mul_one]

private theorem admissibleLead_sum_ones (w : Fin n → ℝ) (d : Fin n →₀ ℕ)
    (hd : ∀ j, d j ≠ 0 → w j = 1) : (admissibleLeadOnes w).sum d = ∑ j, d j := by
  classical
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  by_contra h
  exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd j h⟩)

theorem admissibleLead_mem_exponents_iff (w : Fin n → ℝ) (l : ℕ) (d : Fin n →₀ ℕ) :
    d ∈ admissibleLeadExponents w l ↔ (∀ j, d j ≠ 0 → w j = 1) ∧ ∑ j, d j = l := by
  classical
  rw [admissibleLeadExponents, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨hs, hsub⟩
    have hd : ∀ j, d j ≠ 0 → w j = 1 := fun j hj =>
      (Finset.mem_filter.1 (hsub (Finsupp.mem_support_iff.2 hj))).2
    exact ⟨hd, (admissibleLead_sum_ones w d hd).symm.trans hs⟩
  · rintro ⟨hd, hs⟩
    refine ⟨(admissibleLead_sum_ones w d hd).trans hs, fun j hj => ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hd j (Finsupp.mem_support_iff.1 hj)⟩

private theorem admissibleLead_weight_le (w : Fin n → ℝ) (hw1 : ∀ j, w j ≤ 1) (d : Fin n →₀ ℕ) :
    exponentWeight w d ≤ ∑ j, (d j : ℝ) := by
  unfold exponentWeight
  exact Finset.sum_le_sum fun j _ => by
    have := hw1 j
    have h0 : (0 : ℝ) ≤ d j := Nat.cast_nonneg _
    nlinarith

theorem admissibleLead_rest_upper (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (l : ℕ) (b c : Fin n →₀ ℕ) (hb : b ∈ admissibleLeadRest w l) (hbc : b ≤ c) :
    c ∈ admissibleLeadRest w l := by
  obtain ⟨hbw, hbA⟩ := hb
  have hcw : (l : ℝ) ≤ exponentWeight w c := le_trans hbw (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hbc s) (hw0 s))
  refine ⟨hcw, fun hcA => hbA ?_⟩
  rw [admissibleLead_mem_exponents_iff] at hcA ⊢
  obtain ⟨hcs, hcl⟩ := hcA
  have hbs : ∀ j, b j ≠ 0 → w j = 1 := fun j hj =>
    hcs j (fun h0 => hj (Nat.eq_zero_of_le_zero (h0 ▸ hbc j)))
  refine ⟨hbs, ?_⟩
  have h1 : (l : ℝ) ≤ ∑ j, (b j : ℝ) := by
    rw [← admissibleLead_weight_of_support w b hbs]; exact hbw
  have h2 : ∑ j, b j ≤ ∑ j, c j := Finset.sum_le_sum fun j _ => hbc j
  have h3 : l ≤ ∑ j, b j := by exact_mod_cast h1
  omega

theorem admissibleLead_rest_degree (w : Fin n → ℝ) (hw1 : ∀ j, w j ≤ 1) (l : ℕ)
    (d : Fin n →₀ ℕ) (hd : d ∈ admissibleLeadRest w l) : l + 1 ≤ ∑ j, d j := by
  obtain ⟨hdw, hdA⟩ := hd
  have hle : (l : ℝ) ≤ ∑ j, (d j : ℝ) := le_trans hdw (admissibleLead_weight_le w hw1 d)
  have hle' : l ≤ ∑ j, d j := by exact_mod_cast hle
  rcases Nat.lt_or_ge l (∑ j, d j) with h | h
  · omega
  · exfalso
    have heq : ∑ j, d j = l := le_antisymm h hle'
    apply hdA
    rw [admissibleLead_mem_exponents_iff]
    refine ⟨fun j hj => ?_, heq⟩
    by_contra hwj
    have hlt : w j < 1 := lt_of_le_of_ne (hw1 j) hwj
    have hsum : exponentWeight w d < ∑ j, (d j : ℝ) := by
      unfold exponentWeight
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · have := hw1 i
        have h0 : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
        nlinarith
      · have h0 : (0 : ℝ) < d j := by exact_mod_cast Nat.pos_of_ne_zero hj
        nlinarith
    have : (∑ j, (d j : ℝ)) = l := by exact_mod_cast heq
    linarith

theorem admissibleLead_rest_ones (w : Fin n → ℝ) (l : ℕ) (d : Fin n →₀ ℕ)
    (hd : d ∈ admissibleLeadRest w l) (hs : ∀ j, d j ≠ 0 → w j = 1) : l < ∑ j, d j := by
  obtain ⟨hdw, hdA⟩ := hd
  rw [admissibleLead_weight_of_support w d hs] at hdw
  have hle : l ≤ ∑ j, d j := by exact_mod_cast hdw
  rcases Nat.lt_or_ge l (∑ j, d j) with h | h
  · exact h
  · exact absurd ((admissibleLead_mem_exponents_iff w l d).2 ⟨hs, le_antisymm h hle⟩) hdA

theorem admissibleLead_sub_mem_span (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (l : ℕ) {h : MvPowerSeries (Fin n) κ} (hh : h ∈ (Centre.standard (k := κ) w hw0).ideal l) :
    h - admissibleLeadSum w l h ∈
      Ideal.span ((fun d => (monomial d (1 : κ) : MvPowerSeries (Fin n) κ)) ''
        admissibleLeadRest w l) := by
  classical
  rw [centreIdeal_mem_span_monomial_iff (admissibleLead_rest_upper w hw0 l)]
  intro d hd
  rw [map_sub, admissibleLead_coeff_sum] at hd
  split_ifs at hd with hdA
  · simp at hd
  · rw [sub_zero] at hd
    have hmem := ((Centre.standard (k := κ) w hw0).mem_ideal_iff (φ := AlgEquiv.refl)
      (fun _ => rfl) l h).1 hh d
    exact ⟨hmem hd, hdA⟩

end LargeCharacteristic

end
