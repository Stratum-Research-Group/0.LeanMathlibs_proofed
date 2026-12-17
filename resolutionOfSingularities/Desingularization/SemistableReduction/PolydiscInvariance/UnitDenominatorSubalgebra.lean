import Desingularization.SemistableReduction.PolydiscInvariance.FractionFieldNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TorusLaw
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (w : Desingularization.LogRegularModels.SeminormPoint k K') (B : Subalgebra k K')

def unitDenominatorSubalgebra (hw : w.R = ⊤) (hB : ∀ x ∈ B, w.v x ≤ 1) : Subalgebra k K' where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, w.v b = 1 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb1, rfl⟩ ⟨c, hc, d, hd, hd1, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, by rw [toFun_mul hw, hb1, hd1, one_mul],
      by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb1, rfl⟩ ⟨c, hc, d, hd, hd1, rfl⟩
    have hb0 : b ≠ 0 := fun h => by rw [h, toFun_zero hw] at hb1; exact zero_ne_one hb1
    have hd0 : d ≠ 0 := fun h => by rw [h, toFun_zero hw] at hd1; exact zero_ne_one hd1
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      by rw [toFun_mul hw, hb1, hd1, one_mul], by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' c := ⟨algebraMap k K' c, B.algebraMap_mem c, 1, B.one_mem, w.one, by rw [div_one]⟩

variable {w B} (hw : w.R = ⊤) (hB : ∀ x ∈ B, w.v x ≤ 1)
include hw hB

theorem le_unitDenominatorSubalgebra : B ≤ unitDenominatorSubalgebra w B hw hB := fun x hx => ⟨x, hx, 1, B.one_mem, w.one, by rw [div_one]⟩

theorem toFun_le_one_of_mem_unitDenominatorSubalgebra {x : K'} (hx : x ∈ unitDenominatorSubalgebra w B hw hB) : w.v x ≤ 1 := by
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hx
  rw [toFun_div hw, hb1, div_one]
  exact hB a ha

theorem isUnitIn_unitDenominatorSubalgebra_iff {x : K'} (hx : x ∈ unitDenominatorSubalgebra w B hw hB) : Desingularization.LogRegularModels.IsUnitIn (unitDenominatorSubalgebra w B hw hB) x ↔ w.v x = 1 := by
  constructor
  · rintro ⟨_, hx0, hxi⟩
    have h1 := toFun_le_one_of_mem_unitDenominatorSubalgebra hw hB hx
    have h2 := toFun_le_one_of_mem_unitDenominatorSubalgebra hw hB hxi
    have hm : w.v x * w.v x⁻¹ = 1 := by rw [← toFun_mul hw, mul_inv_cancel₀ hx0, w.one]
    have h0 := w.nonneg x
    have h0' := w.nonneg x⁻¹
    nlinarith
  · intro h1
    obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hx
    have ha1 : w.v a = 1 := by rw [toFun_div hw, hb1, div_one] at h1; exact h1
    have ha0 : a ≠ 0 := fun h => by rw [h, toFun_zero hw] at ha1; exact zero_ne_one ha1
    have hb0 : b ≠ 0 := fun h => by rw [h, toFun_zero hw] at hb1; exact zero_ne_one hb1
    exact ⟨⟨a, ha, b, hb, hb1, rfl⟩, div_ne_zero ha0 hb0, ⟨b, hb, a, ha, ha1, by rw [inv_div]⟩⟩

theorem hasCenter_unitDenominatorSubalgebra : w.HasCenter (unitDenominatorSubalgebra w B hw hB) := by
  refine ⟨fun x _ => by rw [hw]; trivial, fun f hf => ⟨toFun_le_one_of_mem_unitDenominatorSubalgebra hw hB hf, ?_⟩⟩
  rw [isUnitIn_unitDenominatorSubalgebra_iff hw hB hf]
  have := toFun_le_one_of_mem_unitDenominatorSubalgebra hw hB hf
  constructor
  · intro h h'
    rw [h'] at h
    exact lt_irrefl _ h
  · intro h
    exact lt_of_le_of_ne this h

theorem isLocalSubalgebra_unitDenominatorSubalgebra : IsLocalSubalgebra (unitDenominatorSubalgebra w B hw hB) := by
  intro x hx
  by_cases h : w.v x = 1
  · exact Or.inl ((isUnitIn_unitDenominatorSubalgebra_iff hw hB hx).2 h)
  · right
    have hx1 : w.v x < 1 := lt_of_le_of_ne (toFun_le_one_of_mem_unitDenominatorSubalgebra hw hB hx) h
    have hm : (1 - x) ∈ unitDenominatorSubalgebra w B hw hB := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx
    refine (isUnitIn_unitDenominatorSubalgebra_iff hw hB hm).2 (le_antisymm (toFun_le_one_of_mem_unitDenominatorSubalgebra hw hB hm) ?_)
    have := toFun_add_le_max hw (1 - x) x
    rw [sub_add_cancel, w.one] at this
    by_contra hc
    push_neg at hc
    exact absurd (this.trans (max_le hc.le hx1.le)) (by
      intro h'
      have := max_lt hc hx1
      linarith)

theorem maximalIdealNormBounded_unitDenominatorSubalgebra (hc : ∃ c < 1, ∀ a ∈ B, w.v a < 1 → w.v a ≤ c) : CubeTranslations.MaximalIdealNormBounded w (unitDenominatorSubalgebra w B hw hB) := by
  obtain ⟨c, hc1, hc⟩ := hc
  refine ⟨c, hc1, fun f hf => ?_⟩
  obtain ⟨hfR, hfU⟩ := hf
  have hv : w.v f ≠ 1 := fun h => hfU ((isUnitIn_unitDenominatorSubalgebra_iff hw hB hfR).2 h)
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hfR
  rw [toFun_div hw, hb1, div_one] at hv ⊢
  exact hc a ha (lt_of_le_of_ne (hB a ha) hv)

theorem unitDenominatorSubalgebra_le {R : Subalgebra k K'} (hR : w.HasCenter R) (hBR : B ≤ R) : unitDenominatorSubalgebra w B hw hB ≤ R := by
  rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
  have hbR := hBR hb
  have hbU : Desingularization.LogRegularModels.IsUnitIn R b := by
    by_contra h
    have := ((hR.2 b hbR).2).2 h
    rw [hb1] at this
    exact lt_irrefl _ this
  rw [div_eq_mul_inv]
  exact R.mul_mem (hBR ha) hbU.2.2

end
end Desingularization.SemistableReduction.CubeTranslations.TorusLaw
