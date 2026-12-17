import Desingularization.SemistableReduction.SncBlowups.PreparedCharts
namespace Desingularization.SemistableReduction.SingularLocusIdeals.GaussExtensionChartOfIndependentRadius
open MvPolynomial Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (η : Desingularization.LogRegularModels.SeminormPoint k K) (h : η.R = ⊤)
include h

theorem map_mul (x y : K) : η.v (x * y) = η.v x * η.v y :=
  η.mul x (by simp [h]) y (by simp [h])

theorem map_add_le_max (x y : K) : η.v (x + y) ≤ max (η.v x) (η.v y) :=
  η.add x (by simp [h]) y (by simp [h])

theorem map_eq_zero (x : K) : η.v x = 0 ↔ x = 0 := by
  rw [η.supp x (by simp [h])]; simp [Desingularization.LogRegularModels.IsUnitIn, h]

theorem map_zero : η.v 0 = 0 := (map_eq_zero η h 0).2 rfl

theorem map_inv (x : K) : η.v x⁻¹ = (η.v x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, map_zero η h]
  · have := map_mul η h x x⁻¹
    rw [mul_inv_cancel₀ hx, η.one] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)

def valuationSubalgebra : Subalgebra k K where
  carrier := {x | η.v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_mul η h]
    exact mul_le_one₀ ha (η.nonneg _) hb
  one_mem' := by simp [η.one]
  add_mem' {a b} ha hb := (map_add_le_max η h a b).trans (max_le ha hb)
  zero_mem' := by simp [map_zero η h]
  algebraMap_mem' c := η.triv c

theorem mem_valuationSubalgebra {x : K} : x ∈ valuationSubalgebra η h ↔ η.v x ≤ 1 := Iff.rfl

def valuationMaximalIdeal : Ideal (valuationSubalgebra η h) where
  carrier := {x | η.v x < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *
    exact (map_add_le_max η h _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp [map_zero η h]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [map_mul η h]
    calc η.v c * η.v x ≤ 1 * η.v x := mul_le_mul_of_nonneg_right c.2 (η.nonneg _)
      _ < 1 := by simpa using hx

theorem mem_valuationMaximalIdeal {x : valuationSubalgebra η h} : x ∈ valuationMaximalIdeal η h ↔ η.v x < 1 := Iff.rfl

theorem valuationMaximalIdeal_isMaximal : (valuationMaximalIdeal η h).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_valuationMaximalIdeal, η.one], fun J x hle hx hxJ => ?_⟩
  rw [mem_valuationMaximalIdeal, not_lt] at hx
  have hx1 : η.v x = 1 := le_antisymm x.2 hx
  have hx0 : (x : K) ≠ 0 := fun e => by rw [e, map_zero η h] at hx1; exact zero_ne_one hx1
  have hi : (x : K)⁻¹ ∈ valuationSubalgebra η h := by
    rw [mem_valuationSubalgebra, map_inv η h, hx1, inv_one]
  have : (⟨(x : K)⁻¹, hi⟩ : valuationSubalgebra η h) * x = 1 := Subtype.ext (by simp [hx0])
  rw [← this]; exact J.mul_mem_left _ hxJ

abbrev residueField := valuationSubalgebra η h ⧸ valuationMaximalIdeal η h

noncomputable instance instFieldResidueField : Field (residueField η h) :=
  @Ideal.Quotient.field _ _ _ (valuationMaximalIdeal_isMaximal η h)

end Desingularization.SemistableReduction.SingularLocusIdeals.GaussExtensionChartOfIndependentRadius
