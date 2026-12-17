import Mathlib
import Foliation.Curves.GlobalStep.DescentMovesStatements
import Foliation.Curves.GlobalStep.DerivationPowersAndDescent

namespace Foliation.Curves.GlobalStep

theorem derivation_div_eq {k L : Type*} [CommRing k] [Field L] [Algebra k L] (θ : Derivation k L L)
    (x y : L) (hy : y ≠ 0) : θ (x / y) = θ x / y - x / y * (θ y / y) := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem quotientChartScaledDerivationStable : QuotientChartScaledDerivationStable := by
  intro k L _ _ _ _ A θ hA k₀ a e hstep hlast hea hne hek l hl lam Bq
  have hne' : ∀ j ≤ k₀ + 1, e j ≠ 0 := by
    intro j hj
    rcases Nat.lt_or_ge j (k₀ + 1) with h | h
    · exact hne j (by omega)
    · have : j = k₀ + 1 := by omega
      subst this; rw [hek]; exact hne k₀ le_rfl
  have hsub : ∀ y, y ∈ ((A : Set L) ∪
      {y | ∃ j ≤ k₀, ∃ x ∈ a j, y = (x : L) / e j} ∪ {y | ∃ j ≤ k₀, y = lam * e (j + 1) / e j}) →
      y ∈ Bq := fun y hy => Algebra.subset_adjoin hy
  have hAB : ∀ x ∈ A, x ∈ Bq := fun x hx => hsub x (Or.inl (Or.inl hx))
  have hq : ∀ j ≤ k₀, ∀ x ∈ a j, (x : L) / e j ∈ Bq := fun j hj x hx =>
    hsub _ (Or.inl (Or.inr ⟨j, hj, x, hx, rfl⟩))
  have hr : ∀ j ≤ k₀, lam * e (j + 1) / e j ∈ Bq := fun j hj => hsub _ (Or.inr ⟨j, hj, rfl⟩)
  have hth : ∀ j ≤ k₀, ∀ x ∈ a j, θ (x : L) / e (j + 1) ∈ Bq := by
    intro j hj x hx
    rcases Nat.lt_or_ge j k₀ with h | h
    · obtain ⟨z, hz, hzv⟩ := hstep j h x hx
      rw [← hzv]; exact hq (j + 1) (by omega) z hz
    · have : j = k₀ := by omega
      subst this
      obtain ⟨z, hz, hzv⟩ := hlast x hx
      rw [← hzv, hek]; exact hq j le_rfl z hz
  have hlam0 : lam ≠ 0 := div_ne_zero (hne l hl) (hne' (l + 1) (by omega))
  have hlog0 : ∀ i ≤ k₀, lam * θ (e i) / e i ∈ Bq := by
    intro i hi
    obtain ⟨x, hx, hxv⟩ := hea i hi
    have h1 := hne i hi
    have h2 := hne' (i + 1) (by omega)
    have : lam * θ (e i) / e i = θ (x : L) / e (i + 1) * (lam * e (i + 1) / e i) := by
      rw [hxv]; field_simp
    rw [this]; exact Bq.mul_mem (hth i hi x hx) (hr i hi)
  have hlog : ∀ i ≤ k₀ + 1, lam * θ (e i) / e i ∈ Bq := by
    intro i hi
    rcases Nat.lt_or_ge i (k₀ + 1) with h | h
    · exact hlog0 i (by omega)
    · have : i = k₀ + 1 := by omega
      subst this; rw [hek]; exact hlog0 k₀ le_rfl
  have hlam : lam ∈ Bq := by
    have := hr k₀ le_rfl
    rwa [hek, mul_div_assoc, div_self (hne k₀ le_rfl), mul_one] at this
  refine ⟨hlam, ?_, ?_⟩
  ·
    apply leibniz_map_adjoin_le (fun x => lam * θ x) (fun x y => by simp [mul_add])
      (fun x y => by simp only [Derivation.leibniz, smul_eq_mul]; ring) _ Bq le_rfl
    · intro c; simp [Bq.zero_mem]
    · rintro y ((hyA | ⟨j, hj, x, hx, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Bq.mul_mem hlam (hAB _ (hA _ hyA))
      · have h1 := hne j hj
        have h2 := hne' (j + 1) (by omega)
        have : lam * θ ((x : L) / e j) =
            θ (x : L) / e (j + 1) * (lam * e (j + 1) / e j) - (x : L) / e j * (lam * θ (e j) / e j) := by
          rw [derivation_div_eq θ _ _ h1]; field_simp
        show lam * θ ((x : L) / e j) ∈ Bq
        rw [this]
        exact Bq.sub_mem (Bq.mul_mem (hth j hj x hx) (hr j hj)) (Bq.mul_mem (hq j hj x hx) (hlog0 j hj))
      · have h1 := hne j hj
        have h2 := hne' (j + 1) (by omega)
        have h3 := hne l hl
        have h4 := hne' (l + 1) (by omega)
        have : lam * θ (lam * e (j + 1) / e j) = lam * e (j + 1) / e j *
            (lam * θ (e l) / e l - lam * θ (e (l + 1)) / e (l + 1) +
              lam * θ (e (j + 1)) / e (j + 1) - lam * θ (e j) / e j) := by
          simp only [lam]
          rw [derivation_div_eq θ _ _ h1, Derivation.leibniz, derivation_div_eq θ _ _ h4, smul_eq_mul,
            smul_eq_mul]
          field_simp
          ring
        show lam * θ (lam * e (j + 1) / e j) ∈ Bq
        rw [this]
        exact Bq.mul_mem (hr j hj) (Bq.sub_mem (Bq.add_mem (Bq.sub_mem (hlog l (by omega))
          (hlog (l + 1) (by omega))) (hlog (j + 1) (by omega))) (hlog j (by omega)))
  ·
    intro μ hμ
    have fin : ∀ x : L, x ≠ 0 → ∃ n : ℤ, μ x = (n : WithTop ℤ) := fun x hx =>
      (WithTop.ne_top_iff_exists.mp ((μ.ne_top_iff).mpr hx)).imp fun n h => h.symm
    obtain ⟨Λ, hΛ⟩ := fin lam hlam0
    constructor
    · intro j hj
      have h1 := hne j hj
      have h2 := hne' (j + 1) (by omega)
      have hr0 : lam * e (j + 1) / e j ≠ 0 := div_ne_zero (mul_ne_zero hlam0 h2) h1
      obtain ⟨R, hR⟩ := fin _ hr0
      obtain ⟨B, hB⟩ := fin _ h1
      obtain ⟨C, hC⟩ := fin _ h2
      have hpos := hμ _ (hr j hj)
      have heq : lam * e (j + 1) / e j * e j = lam * e (j + 1) := by field_simp
      have hv := congrArg μ heq
      rw [AddValuation.map_mul, AddValuation.map_mul, hR, hB, hC, hΛ] at hv
      rw [hR] at hpos
      rw [hB, hC, hΛ]
      norm_cast at hv hpos ⊢
      omega
    · have h3 := hne l hl
      have h4 := hne' (l + 1) (by omega)
      obtain ⟨B, hB⟩ := fin _ h3
      obtain ⟨C, hC⟩ := fin _ h4
      have heq : lam * e (l + 1) = e l := by simp only [lam]; field_simp
      have hv := congrArg μ heq
      rw [AddValuation.map_mul, hΛ, hB, hC] at hv
      rw [hB, hC, hΛ]
      norm_cast at hv ⊢
      omega

end Foliation.Curves.GlobalStep
