import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OrthogonalResidueExtension
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

def valuationSubring (K1 : Subfield Kb) : Subring Kb := K1.toSubring ⊓ closedUnitBall

theorem mem_valuationRing_extension {K1 : Subfield Kb} {x : Kb} : x ∈ valuationSubring K1 ↔ x ∈ K1 ∧ ‖x‖ ≤ 1 := Iff.rfl

def maximalIdeal (K1 : Subfield Kb) : Ideal (valuationSubring K1) where
  carrier := {x | ‖(x : Kb)‖ < 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : Kb) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show ‖((c * x : valuationSubring K1) : Kb)‖ < 1
    push_cast
    rw [norm_mul]
    have hc : ‖(c : Kb)‖ ≤ 1 := (mem_valuationRing_extension.1 c.2).2
    have hx' : ‖(x : Kb)‖ < 1 := hx
    nlinarith [norm_nonneg (c : Kb), norm_nonneg (x : Kb)]

theorem mem_maximalIdeal_extension {K1 : Subfield Kb} {x : valuationSubring K1} : x ∈ maximalIdeal K1 ↔ ‖(x : Kb)‖ < 1 := Iff.rfl

instance instIsMaximalMaximalIdeal (K1 : Subfield Kb) : (maximalIdeal K1).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_maximalIdeal_extension], fun J x hJ hx hxJ => ?_⟩
  rw [mem_maximalIdeal_extension, not_lt] at hx
  have hx1 : ‖(x : Kb)‖ = 1 := le_antisymm (mem_valuationRing_extension.1 x.2).2 hx
  have hx0 : (x : Kb) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx1
    exact zero_ne_one hx1
  have hy : (x : Kb)⁻¹ ∈ valuationSubring K1 :=
    mem_valuationRing_extension.2 ⟨K1.inv_mem (mem_valuationRing_extension.1 x.2).1, by rw [norm_inv, hx1, inv_one]⟩
  have e : (⟨_, hy⟩ : valuationSubring K1) * x = 1 := Subtype.ext (by push_cast; exact inv_mul_cancel₀ hx0)
  rw [← e]
  exact J.mul_mem_left _ hxJ

abbrev residueField (K1 : Subfield Kb) := valuationSubring K1 ⧸ maximalIdeal K1

noncomputable instance instFieldResidueField (K1 : Subfield Kb) : Field (residueField K1) := Ideal.Quotient.field _

noncomputable abbrev residue (K1 : Subfield Kb) : valuationSubring K1 →+* residueField K1 := Ideal.Quotient.mk _

theorem residue_eq_zero {K1 : Subfield Kb} {x : valuationSubring K1} : residue K1 x = 0 ↔ ‖(x : Kb)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem residue_eq {K1 : Subfield Kb} {x y : valuationSubring K1} : residue K1 x = residue K1 y ↔ ‖(x : Kb) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero]; rfl

theorem residue_surjective (K1 : Subfield Kb) : Function.Surjective (residue K1) := Ideal.Quotient.mk_surjective

def completionResidueField (Kc K1 : Subfield Kb) (h : Kc ≤ K1) : Subfield (residueField K1) where
  carrier := {y | ∃ x : valuationSubring K1, (x : Kb) ∈ Kc ∧ residue K1 x = y}
  zero_mem' := ⟨0, Kc.zero_mem, map_zero _⟩
  one_mem' := ⟨1, Kc.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, Kc.add_mem ha hb, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, Kc.mul_mem ha hb, map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, Kc.neg_mem ha, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h1 : ‖(a : Kb)‖ < 1
    · rw [residue_eq_zero.2 h1, inv_zero]; exact ⟨0, Kc.zero_mem, map_zero _⟩
    · have ha1 : ‖(a : Kb)‖ = 1 := le_antisymm (mem_valuationRing_extension.1 a.2).2 (not_lt.1 h1)
      have ha0 : (a : Kb) ≠ 0 := by intro h0; rw [h0, norm_zero] at ha1; exact zero_ne_one ha1
      have hy : (a : Kb)⁻¹ ∈ valuationSubring K1 :=
        mem_valuationRing_extension.2 ⟨h (Kc.inv_mem ha), by rw [norm_inv, ha1, inv_one]⟩
      refine ⟨⟨_, hy⟩, Kc.inv_mem ha, ?_⟩
      have e : (⟨_, hy⟩ : valuationSubring K1) * a = 1 := Subtype.ext (by push_cast; exact inv_mul_cancel₀ ha0)
      have e2 := congrArg (residue K1) e
      rw [map_mul, map_one] at e2
      exact (eq_inv_of_mul_eq_one_left e2)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
