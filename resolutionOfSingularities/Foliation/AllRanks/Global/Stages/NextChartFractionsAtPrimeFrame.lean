import Foliation.AllRanks.Global.Stages.IntegralClosureOfIdealPowers
import Foliation.AllRanks.Global.Stages.EtaleChartPrimesLieOver

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages Pointwise

universe u

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem locE_integrallyClosed_and_integralClosure_le_of_dominates (B : Subalgebra k E) (hB : IsIntClosedInFracE B) (Q : Ideal B) (hQ : Q.IsPrime) (R1 : Subalgebra k E)
    (hdom : Dominates (locE B Q) R1) :
    (∀ y ∈ IntermediateField.adjoin k (B : Set E), IsIntegral (locE B Q) y → y ∈ locE B Q) ∧
    ((integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra ≤ locE B Q) ∧
    ∃ M : Ideal ↥((integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra),
      M.IsPrime ∧ ∀ y, y ∉ M ↔ ((y : E) ≠ 0 ∧ (y : E)⁻¹ ∈ locE B Q) := by
  set S1 := (integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra with hS1
  set O := locE B Q with hOdef
  have hOeq : O = Statement.RationalCharts.localizationAt B Q := localizationAt_inverses_eq_localizationAt_fractions B Q hQ
  have hBO : B ≤ O := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hloc : IsLocalRing O := by rw [hOeq]; exact Local.Slicing.isLocalRing_localizationAt B Q hQ
  have hic : IsIntegrallyClosed B := (KummerCharts.isIntegrallyClosed_subalgebra_iff B).2 (fun x hx hfr => hB x hfr hx)
  have hicO : IsIntegrallyClosed (Statement.RationalCharts.localizationAt B Q) := Local.Slicing.isIntegrallyClosed_localizationAt B Q hQ hic
  have hOice : ∀ y ∈ IntermediateField.adjoin k (B : Set E), IsIntegral O y → y ∈ O := by
    intro y hya hyO
    rw [IntermediateField.mem_adjoin_iff_div] at hya
    obtain ⟨a, ha, b, hb, rfl⟩ := hya
    rw [Algebra.adjoin_eq] at ha hb
    by_cases hb0 : b = 0
    · rw [hb0, div_zero]; exact O.zero_mem
    · rw [hOeq] at hyO ⊢
      exact (KummerCharts.isIntegrallyClosed_subalgebra_iff _).1 hicO _ hyO
        ⟨a, (hOeq ▸ hBO) ha, b, (hOeq ▸ hBO) hb, hb0, rfl⟩
  have hS1O : S1 ≤ O := fun y hy => hOice y hy.2 (isIntegral_mono_subalgebra hdom.1 hy.1)
  have hunit : ∀ z : O, IsUnit z ↔ ((z : E) ≠ 0 ∧ (z : E)⁻¹ ∈ O) := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      have h2 : ((w : O) : E) * (((w⁻¹ : Oˣ) : O) : E) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      refine ⟨left_ne_zero_of_mul_eq_one h2, ?_⟩
      rw [inv_eq_of_mul_eq_one_right h2]
      exact ((w⁻¹ : Oˣ) : O).2
    · rintro ⟨h0, hinv⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      show (z : E) * (z : E)⁻¹ = 1
      exact mul_inv_cancel₀ h0
  refine ⟨hOice, hS1O, (IsLocalRing.maximalIdeal O).comap (Subalgebra.inclusion hS1O), Ideal.comap_isPrime _ _, ?_⟩
  intro y
  show Subalgebra.inclusion hS1O y ∉ IsLocalRing.maximalIdeal O ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, hunit]
  rfl

theorem dominates_locE_comap {B B'' : Subalgebra k E} (hBB : B ≤ B'') (Q'' : Ideal B'') (hQ'' : Q''.IsPrime) :
    Dominates (locE B'' Q'') (locE B (Q''.comap (Subalgebra.inclusion hBB))) := by
  have hQ : (Q''.comap (Subalgebra.inclusion hBB)).IsPrime := Ideal.IsPrime.comap _
  have hQQ : ∀ b : B, b ∉ Q''.comap (Subalgebra.inclusion hBB) → (⟨b, hBB b.2⟩ : B'') ∉ Q'' := fun b hb => hb
  have hle := locE_mono_of_prime_trace hBB hQQ
  refine ⟨hle, ?_⟩
  rintro y ⟨hy, hyU⟩
  refine ⟨hle hy, fun hU => ?_⟩
  have hy' : y ∈ Statement.RationalCharts.localizationAt B (Q''.comap (Subalgebra.inclusion hBB)) := by
    rw [← localizationAt_inverses_eq_localizationAt_fractions B _ hQ]; exact hy
  obtain ⟨a, b, hb, rfl⟩ := (Local.Slicing.mem_localizationAt_iff B _ hQ _).1 hy'
  by_cases ha : a ∈ Q''.comap (Subalgebra.inclusion hBB)
  · exact not_isUnitIn_localizationAt_div_of_mem_prime hQ'' (a := ⟨a, hBB a.2⟩) (b := ⟨b, hBB b.2⟩) ha (hQQ b hb) rfl hU
  · apply hyU
    have hb0 : (b : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B _ hQ hb
    have ha0 : (a : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B _ hQ ha
    refine ⟨hy, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2)) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))

theorem setPow_pow_div_pow_mem {A Loc : Subalgebra k E} {G : Set E} (hGA : G ⊆ A) {f : E} {N' : ℕ}
    (hG : ∀ F ∈ G, F ^ N' / f ∈ Loc) : ∀ (m : ℕ), ∀ p ∈ G ^ m, p ∈ A ∧ p ^ N' / f ^ m ∈ Loc := by
  intro m
  induction m with
  | zero =>
    intro p hp
    rw [pow_zero, Set.mem_one] at hp
    subst hp
    refine ⟨A.one_mem, ?_⟩
    rw [one_pow, pow_zero, div_one]; exact Loc.one_mem
  | succ m ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hp
    obtain ⟨haA, ha'⟩ := ih a ha
    refine ⟨A.mul_mem haA (hGA hb), ?_⟩
    rw [mul_pow, pow_succ, ← div_mul_div_comm]
    exact Loc.mul_mem ha' (hG b hb)

end

end Foliation.AllRanks.Global.Stages

end
