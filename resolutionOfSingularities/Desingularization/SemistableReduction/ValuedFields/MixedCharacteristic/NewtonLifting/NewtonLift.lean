import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.AdicCompleteLift
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

universe u₁ u₂ u₃ u₄

theorem exists_correction_mem_pow {C : Type*} [Field C] (vC : Valuation C ℝ≥0) (ϖ π π' : vC.integer)
    (h0 : ϖ ≠ 0) (h1 : π = ϖ * π') (h2 : vC (π : C) < vC (ϖ : C) ^ 2) :
    ∃ (ε : vC.integer) (K : ℕ) (c : vC.integer), π' = ϖ * ε ∧ ε ^ K = c * π := by
  have h0' : (ϖ : C) ≠ 0 := fun h => h0 (Subtype.ext h)
  have hv0 : vC (ϖ : C) ≠ 0 := (Valuation.ne_zero_iff _).2 h0'
  have h3 : vC ((π' : C) / ϖ) < 1 := by
    rw [map_div₀, div_lt_one (pos_iff_ne_zero.2 hv0)]
    rw [h1, Subring.coe_mul, map_mul, sq] at h2
    exact lt_of_mul_lt_mul_left' h2
  refine ⟨⟨(π' : C) / ϖ, h3.le⟩, ?_⟩
  have hε : π' = ϖ * ⟨(π' : C) / ϖ, h3.le⟩ := Subtype.ext (by
    rw [Subring.coe_mul]; field_simp)
  by_cases hπ : (π : C) = 0
  · refine ⟨1, 0, hε, Subtype.ext ?_⟩
    have : (π' : C) = 0 := by
      rw [h1, Subring.coe_mul] at hπ
      exact (mul_eq_zero.1 hπ).resolve_left h0'
    simp [this]
  · obtain ⟨K, hK⟩ := NNReal.exists_pow_lt_of_lt_one
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vC).2 hπ)) h3
    have hc : vC (((π' : C) / ϖ) ^ K / π) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vC).2 hπ))).2 hK.le
    refine ⟨K, ⟨_, hc⟩, hε, Subtype.ext ?_⟩
    rw [Subring.coe_mul, SubmonoidClass.coe_pow]
    field_simp

theorem exists_lift_of_newtonData : lift.{u₁, u₂, u₃, u₄} := by
  intro C _ vC B V' R _ _ _ _ _ _ _ _ _ _ _ _ _ ϖ π π' h0 h1 h2 hH hΩ
  obtain ⟨ε, K, c, hε, hK⟩ := exists_correction_mem_pow vC ϖ π π' h0 h1 h2
  have hw : algebraMap vC.integer R ϖ = algebraMap B R (algebraMap vC.integer B ϖ) :=
    IsScalarTower.algebraMap_apply _ _ _ _
  have e1 : algebraMap vC.integer R π =
      algebraMap B R (algebraMap vC.integer B ϖ) ^ 2 * algebraMap vC.integer R ε := by
    rw [h1, hε, ← hw, ← map_pow, ← map_mul]; congr 1; ring
  have e2 : algebraMap vC.integer R π' =
      algebraMap B R (algebraMap vC.integer B ϖ) * algebraMap vC.integer R ε := by
    rw [hε, ← hw, ← map_mul]
  have hK' : algebraMap vC.integer R ε ^ K = algebraMap vC.integer R c *
      (algebraMap B R (algebraMap vC.integer B ϖ) ^ 2 * algebraMap vC.integer R ε) := by
    rw [← e1, ← map_pow, hK, map_mul]
  rw [e2]
  suffices key : ∀ a : R,
      a = algebraMap B R (algebraMap vC.integer B ϖ) ^ 2 * algebraMap vC.integer R ε →
      IsAdicComplete (Ideal.span {a}) R → ∀ f : V' →ₐ[B] R ⧸ Ideal.span {a},
        ∃! F : V' →ₐ[B] R, ∀ (x : V') (r : R), Ideal.Quotient.mk (Ideal.span {a}) r = f x →
          F x - r ∈ Ideal.span {(algebraMap B R (algebraMap vC.integer B ϖ) *
            algebraMap vC.integer R ε)} from key _ e1
  rintro _ rfl hc f
  have hreg : ∀ r : R, algebraMap B R (algebraMap vC.integer B ϖ) * r = 0 → r = 0 := fun r hr => by
    rw [← hw, ← Algebra.smul_def] at hr
    exact (smul_eq_zero.1 hr).resolve_left h0
  have : IsAdicComplete (Ideal.span {algebraMap vC.integer R ε}) R :=
    isAdicComplete_of_pow_mem _ _ (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩) K
      (Ideal.mem_span_singleton'.2 ⟨_, hK'.symm⟩) hc
  refine exists_lift_of_isAdicComplete (algebraMap vC.integer B ϖ) hH (fun x => ?_) hreg _ K
    (Ideal.mem_span_singleton'.2 ⟨algebraMap vC.integer R c *
      algebraMap B R (algebraMap vC.integer B ϖ), by rw [hK']; ring⟩) f
  rw [← algebraMap_smul V', ← IsScalarTower.algebraMap_apply]
  exact hΩ x

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting
