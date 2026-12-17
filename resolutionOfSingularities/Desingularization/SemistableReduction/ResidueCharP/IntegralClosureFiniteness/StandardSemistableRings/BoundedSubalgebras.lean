import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem exists_ne_zero_valuation_mul_le_one {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) (hnt : ∃ t : C, vC t ≠ 0 ∧ vC t ≠ 1) (z : K) :
    ∃ γ : C, γ ≠ 0 ∧ vC γ ≤ 1 ∧ w (algebraMap C K γ * z) ≤ 1 := by
  obtain ⟨ϖ, h0, h1⟩ : ∃ ϖ : C, vC ϖ ≠ 0 ∧ vC ϖ < 1 := by
    obtain ⟨t, ht0, ht1⟩ := hnt
    rcases lt_or_gt_of_ne ht1 with h | h
    · exact ⟨t, ht0, h⟩
    · refine ⟨t⁻¹, by rw [map_inv₀]; exact inv_ne_zero ht0, ?_⟩
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  by_cases hz : z = 0
  · exact ⟨1, one_ne_zero, by simp, by simp [hz]⟩
  have hwz : w z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (a := (w z)⁻¹) (pos_iff_ne_zero.mpr (inv_ne_zero hwz)) h1
  refine ⟨ϖ ^ N, pow_ne_zero _ ((Valuation.ne_zero_iff _).mp h0), ?_, ?_⟩
  · rw [map_pow]; exact pow_le_one' h1.le N
  · rw [map_mul, hw, map_pow]
    calc vC ϖ ^ N * w z ≤ (w z)⁻¹ * w z := mul_le_mul' hN.le le_rfl
      _ = 1 := inv_mul_cancel₀ hwz

theorem exists_fg_subalgebra_valuation_le_one_isFractionRing {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    {w : Valuation K ℝ≥0} (hw : ∀ a : C, w (algebraMap C K a) = vC a) (hnt : ∃ t : C, vC t ≠ 0 ∧ vC t ≠ 1)
    (hK : Algebra.EssFiniteType C K) :
    ∃ A : Subalgebra vC.integer K, A.FG ∧ (∀ g ∈ A, w g ≤ 1) ∧ IsFractionRing A K := by
  classical
  choose γ hγ0 hγ1 hγ2 using exists_ne_zero_valuation_mul_le_one hw hnt
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff C K).mp hK
  let A : Subalgebra vC.integer K := Algebra.adjoin vC.integer ((σ.image fun z => algebraMap C K (γ z) * z : Finset K) : Set K)
  have hcm : ∀ (c : C), vC c ≤ 1 → ∀ y ∈ A, algebraMap C K c * y ∈ A := by
    intro c hc y hy
    exact A.mul_mem (A.algebraMap_mem (⟨c, hc⟩ : vC.integer)) hy
  have key : ∀ y ∈ Algebra.adjoin C (σ : Set K), ∃ d : C, d ≠ 0 ∧ vC d ≤ 1 ∧ algebraMap C K d * y ∈ A := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      exact ⟨γ z, hγ0 z, hγ1 z, Algebra.subset_adjoin (by
        rw [Finset.coe_image]; exact ⟨z, hz, rfl⟩)⟩
    | algebraMap c =>
      refine ⟨γ (algebraMap C K c), hγ0 _, hγ1 _, ?_⟩
      have h := hγ2 (algebraMap C K c)
      rw [← map_mul, hw] at h
      rw [← map_mul]
      exact A.algebraMap_mem (⟨_, h⟩ : vC.integer)
    | add y1 y2 _ _ h1 h2 =>
      obtain ⟨d1, a1, b1, c1⟩ := h1
      obtain ⟨d2, a2, b2, c2⟩ := h2
      refine ⟨d1 * d2, mul_ne_zero a1 a2, by rw [map_mul]; exact mul_le_one' b1 b2, ?_⟩
      have : algebraMap C K (d1 * d2) * (y1 + y2)
          = algebraMap C K d2 * (algebraMap C K d1 * y1) + algebraMap C K d1 * (algebraMap C K d2 * y2) := by
        rw [map_mul]; ring
      rw [this]
      exact A.add_mem (hcm _ b2 _ c1) (hcm _ b1 _ c2)
    | mul y1 y2 _ _ h1 h2 =>
      obtain ⟨d1, a1, b1, c1⟩ := h1
      obtain ⟨d2, a2, b2, c2⟩ := h2
      refine ⟨d1 * d2, mul_ne_zero a1 a2, by rw [map_mul]; exact mul_le_one' b1 b2, ?_⟩
      have : algebraMap C K (d1 * d2) * (y1 * y2) = (algebraMap C K d1 * y1) * (algebraMap C K d2 * y2) := by
        rw [map_mul]; ring
      rw [this]
      exact A.mul_mem c1 c2
  refine ⟨A, Subalgebra.fg_adjoin_finset _, ?_, ?_⟩
  · intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Finset.coe_image] at hz
      obtain ⟨z', _, rfl⟩ := hz
      exact hγ2 z'
    | algebraMap c =>
      have : w (algebraMap C K (c : C)) ≤ 1 := by rw [hw]; exact c.2
      exact this
    | add y1 y2 _ _ h1 h2 => exact (w.map_add_le h1 h2)
    | mul y1 y2 _ _ h1 h2 => rw [map_mul]; exact mul_le_one' h1 h2
  · have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr Subtype.val_injective
    refine IsFractionRing.of_field A K fun z => ?_
    obtain ⟨t, ht, htu, hzt⟩ := hσ z
    obtain ⟨d1, a1, b1, c1⟩ := key t ht
    obtain ⟨d2, a2, b2, c2⟩ := key _ hzt
    refine ⟨⟨_, hcm _ b1 _ c2⟩, ⟨_, hcm _ b2 _ c1⟩, ?_⟩
    have ht0 : t ≠ 0 := htu.ne_zero
    have e1 : algebraMap C K d1 ≠ 0 := by simpa using a1
    have e2 : algebraMap C K d2 ≠ 0 := by simpa using a2
    show z = (algebraMap C K d1 * (algebraMap C K d2 * (z * t))) / (algebraMap C K d2 * (algebraMap C K d1 * t))
    field_simp

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
