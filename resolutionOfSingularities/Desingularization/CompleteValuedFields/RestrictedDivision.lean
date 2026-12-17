import Desingularization.CompleteValuedFields.RestrictedSubmodule
open MvPowerSeries

namespace Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {r s : ℕ}

noncomputable def keysNormGt (x : Fin s → MvPowerSeries (Fin r) E) (t : ℝ) : Finset (PositionKey r s) := by
  classical
  exact if h : {ρ | t < ‖coeffAt x ρ‖}.Finite then h.toFinset.image positionKey else ∅

lemma mem_keysNormGt_iff {x : Fin s → MvPowerSeries (Fin r) E} (hx : AllRestricted x) {t : ℝ} (ht : 0 < t)
    (k : PositionKey r s) : k ∈ keysNormGt x t ↔ ∃ ρ, t < ‖coeffAt x ρ‖ ∧ positionKey ρ = k := by
  have hfin : {ρ | t < ‖coeffAt x ρ‖}.Finite :=
    (finite_setOf_le_norm_coeffAt hx ht).subset fun ρ (h : t < ‖coeffAt x ρ‖) => show t ≤ _ from le_of_lt h
  simp [keysNormGt, hfin]

lemma norm_sub_le_max (a b : E) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma coeffAt_sub (x y : Fin s → MvPowerSeries (Fin r) E) (ρ) : coeffAt (x - y) ρ = coeffAt x ρ - coeffAt y ρ := by
  simp [coeffAt]

lemma sub_mem {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : IsRestrictedSubmodule M) {x y}
    (hx : x ∈ M) (hy : y ∈ M) : x - y ∈ M := by
  have : (C (σ := Fin r) (-1 : E)) • y = -y := by
    funext i; simp [Pi.smul_apply, smul_eq_mul, map_neg, map_one]
  rw [sub_eq_add_neg, ← this]
  exact hM.add _ hx _ (hM.smul _ (isRestricted_C _) _ hy)

lemma isRestricted_monomial (ν : Fin r →₀ ℕ) (a : E) : IsRestricted (monomial ν a) := by
  intro ε hε
  refine (Set.finite_singleton ν).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_monomial] at hI
  by_contra h
  rw [Set.mem_singleton_iff] at h
  rw [if_neg h, norm_zero] at hI; linarith

lemma coeffAt_monomial_smul (ν : Fin r →₀ ℕ) (a : E) (y : Fin s → MvPowerSeries (Fin r) E) (ρ) :
    coeffAt (monomial ν a • y) ρ = if ν ≤ ρ.2 then a * coeffAt y (ρ.1, ρ.2 - ν) else 0 := by
  simp only [coeffAt, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul]

section
variable {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : IsRestrictedSubmodule M)
  {B : Finset (Fin s × (Fin r →₀ ℕ))} {g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E}
  {ε : ℝ} (hε : 1 / 2 ≤ ε) (hgM : ∀ β ∈ B, g β ∈ M) (hg1 : ∀ β ∈ B, coeffAt (g β) β = 1)
  (hgle : ∀ β ∈ B, ∀ ρ, ‖coeffAt (g β) ρ‖ ≤ 1) (hgε : ∀ β ∈ B, ∀ ρ, positionKey β < positionKey ρ → ‖coeffAt (g β) ρ‖ ≤ ε)
  (hdiv : ∀ x ∈ M, ∀ π, IsLeadingPosition x π → ∃ β ∈ B, ∃ ν, π = (β.1, β.2 + ν))
include hM hε hgM hg1 hgle hgε hdiv

lemma exists_division_norm_le_mul (N : ℝ) (hN : 0 < N) (x : Fin s → MvPowerSeries (Fin r) E) (hx : x ∈ M)
    (hxN : ∀ ρ, ‖coeffAt x ρ‖ ≤ N) :
    ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E, (∀ β μ, ‖coeff μ (c β)‖ ≤ N) ∧
      (∀ β, {μ | coeff μ (c β) ≠ 0}.Finite) ∧ x - ∑ β ∈ B, c β • g β ∈ M ∧
      ∀ ρ, ‖coeffAt (x - ∑ β ∈ B, c β • g β) ρ‖ ≤ ε * N := by
  classical
  have hεN : 0 < ε * N := mul_pos (by linarith) hN
  suffices H : ∀ S : Finset (PositionKey r s), ∀ x ∈ M, keysNormGt x (ε * N) = S → (∀ ρ, ‖coeffAt x ρ‖ ≤ N) →
      ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E, (∀ β μ, ‖coeff μ (c β)‖ ≤ N) ∧
        (∀ β, {μ | coeff μ (c β) ≠ 0}.Finite) ∧ x - ∑ β ∈ B, c β • g β ∈ M ∧
        ∀ ρ, ‖coeffAt (x - ∑ β ∈ B, c β • g β) ρ‖ ≤ ε * N from H _ x hx rfl hxN
  intro S
  induction S using (wellFounded_replacesBySmaller (α := PositionKey r s)).induction with | h S ih => ?_
  intro x hx hS hxN
  by_cases hsmall : ∀ ρ, ‖coeffAt x ρ‖ ≤ ε * N
  · exact ⟨0, by simp [hN.le], by simp, by simpa using hx, by simpa using hsmall⟩
  push Not at hsmall
  obtain ⟨ρ0, hρ0⟩ := hsmall
  have hx0 : coeffAt x ρ0 ≠ 0 := fun h => by rw [h, norm_zero] at hρ0; linarith
  obtain ⟨π, hπ⟩ := exists_isLeadingPosition (hM.restr x hx) hx0
  obtain ⟨β, hβ, ν, hπβ⟩ := hdiv x hx π hπ
  set a := coeffAt x π with ha
  have haN : ‖a‖ ≤ N := hxN π
  have haε : ε * N < ‖a‖ := lt_of_lt_of_le hρ0 (hπ.2.1 ρ0)
  set m := monomial ν a with hm
  set x' := x - m • g β with hx'
  have hx'M : x' ∈ M := sub_mem hM hx (hM.smul _ (isRestricted_monomial ν a) _ (hgM β hβ))
  have hK1 : ∀ ρ, ‖coeffAt (m • g β) ρ‖ ≤ ‖a‖ := by
    intro ρ
    rw [hm, coeffAt_monomial_smul]
    split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hgle β hβ _)
    · simp
  have hK2 : ∀ ρ, positionKey π < positionKey ρ → ‖coeffAt (m • g β) ρ‖ ≤ ε * N := by
    intro ρ hρ
    rw [hm, coeffAt_monomial_smul]
    split_ifs with hν
    · have hρe : ρ = (ρ.1, (ρ.2 - ν) + ν) := by simp [tsub_add_cancel_of_le hν]
      rw [hπβ, hρe, positionKey_add_lt_iff] at hρ
      rw [norm_mul]
      calc ‖a‖ * ‖coeffAt (g β) (ρ.1, ρ.2 - ν)‖ ≤ N * ε :=
            mul_le_mul haN (hgε β hβ _ hρ) (norm_nonneg _) hN.le
        _ = ε * N := mul_comm _ _
    · simp [hεN.le]
  have hCoeffAtEqZero : coeffAt x' π = 0 := by
    rw [hx', coeffAt_sub, hm, coeffAt_monomial_smul]
    have hν : ν ≤ π.2 := by rw [hπβ]; exact le_add_self
    rw [if_pos hν]
    have : (π.1, π.2 - ν) = β := by rw [hπβ]; simp
    rw [this, hg1 β hβ, mul_one, ha, sub_self]
  have hx'N : ∀ ρ, ‖coeffAt x' ρ‖ ≤ N := fun ρ => by
    rw [hx', coeffAt_sub]
    exact (norm_sub_le_max _ _).trans (max_le (hxN ρ) ((hK1 ρ).trans haN))
  have hdesc : ReplacesBySmaller (keysNormGt x' (ε * N)) S := by
    rw [← hS]
    refine ⟨positionKey π, (mem_keysNormGt_iff (hM.restr x hx) hεN _).2 ⟨π, haε, rfl⟩, ?_⟩
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := (mem_keysNormGt_iff (hM.restr x' hx'M) hεN _).1 hk
    rcases lt_trichotomy (positionKey ρ) (positionKey π) with h | h | h
    · exact Or.inr h
    · exfalso; rw [positionKey_injective h, hCoeffAtEqZero, norm_zero] at hρ; linarith
    · left
      refine ⟨(mem_keysNormGt_iff (hM.restr x hx) hεN _).2 ⟨ρ, ?_, rfl⟩, ne_of_gt h⟩
      by_contra hle
      push Not at hle
      have : ‖coeffAt x' ρ‖ ≤ ε * N := by
        rw [hx', coeffAt_sub]
        exact (norm_sub_le_max _ _).trans (max_le hle (hK2 ρ h))
      linarith
  obtain ⟨c', hc'N, hc'fin, hc'M, hc'ε⟩ := ih _ hdesc x' hx'M rfl hx'N
  let c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E := fun γ => c' γ + if γ = β then m else 0
  have hsum : ∑ γ ∈ B, c γ • g γ = ∑ γ ∈ B, c' γ • g γ + m • g β := by
    simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      if_pos hβ]
  have heq : x - ∑ γ ∈ B, c γ • g γ = x' - ∑ γ ∈ B, c' γ • g γ := by
    rw [hsum, hx']; abel
  refine ⟨c, ?_, ?_, by rw [heq]; exact hc'M, by rw [heq]; exact hc'ε⟩
  · intro γ μ
    simp only [c, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc'N γ μ) ?_)
    split_ifs
    · rw [hm, coeff_monomial]; split_ifs
      · exact haN
      · simp [hN.le]
    · simp [hN.le]
  · intro γ
    refine ((hc'fin γ).union (Set.finite_singleton ν)).subset fun μ hμ => ?_
    simp only [Set.mem_ofPred_eq, c, map_add] at hμ
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at hno
    apply hμ
    rw [hno.1, zero_add]
    split_ifs
    · rw [hm, coeff_monomial, if_neg hno.2]
    · simp

end

end Desingularization.NonarchimedeanAnalysis.TateAlgebraDivision
