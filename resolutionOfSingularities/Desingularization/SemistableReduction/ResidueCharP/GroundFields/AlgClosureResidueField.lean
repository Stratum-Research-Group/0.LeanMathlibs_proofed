import Desingularization.SemistableReduction.ResidueCharP.GroundFields.ValuedAlgClosure
noncomputable section
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
universe u
variable {Eb : Type u} [Field Eb] (v : Valuation Eb ℝ≥0)

def maximalIdeal : Ideal v.integer where
  carrier := {x | v (x : Eb) < 1}
  zero_mem' := by show v ((0 : v.integer) : Eb) < 1; simp
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (v.map_add _ _) (max_lt ha hb)
  smul_mem' := fun c x hx => by
    show v ((c * x : v.integer) : Eb) < 1
    rw [Subring.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hx

instance instIsMaximalMaximalIdeal : (maximalIdeal v).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have : v ((1 : v.integer) : Eb) < 1 := h
    simp at this
  · have h1 : v (x : Eb) = 1 := le_antisymm x.2 (not_lt.1 hx)
    have hx0 : (x : Eb) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hinv : v ((x : Eb)⁻¹) ≤ 1 := by rw [map_inv₀, h1, inv_one]
    have e : (1 : v.integer) = (⟨(x : Eb)⁻¹, hinv⟩ : v.integer) * x :=
      Subtype.ext (inv_mul_cancel₀ hx0).symm
    rw [e]
    exact J.mul_mem_left _ hxJ

def residueField : Type u := v.integer ⧸ maximalIdeal v

instance instFieldResidueField : Field (residueField v) := Ideal.Quotient.field (maximalIdeal v)

def residue : v.integer →+* residueField v := Ideal.Quotient.mk (maximalIdeal v)

theorem residue_surjective : Function.Surjective (residue v) := Ideal.Quotient.mk_surjective

theorem residue_eq_zero_iff (x : v.integer) : residue v x = 0 ↔ v (x : Eb) < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

instance instIsAlgClosedResidueField [IsAlgClosed Eb] : IsAlgClosed (residueField v) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hq, hdeg, hqm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts p).2 (map_surjective (residue v) (residue_surjective v) p)) hp
  have hnd : q.natDegree ≠ 0 := by
    rw [hdeg]
    exact hirr.natDegree_pos.ne'
  have hd : (q.map v.integer.subtype).degree ≠ 0 := by
    rw [degree_eq_natDegree (hqm.map _).ne_zero, hqm.natDegree_map]
    exact_mod_cast hnd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hd
  have ha2 : eval₂ v.integer.subtype a q = 0 := by rwa [IsRoot.def, eval_map] at ha
  have hint : IsIntegral v.integer a := ⟨q, hqm, ha2⟩
  have hav : v a ≤ 1 := (Valuation.integer.integers v).mem_of_integral hint
  refine ⟨residue v ⟨a, hav⟩, ?_⟩
  have h0 : q.eval (⟨a, hav⟩ : v.integer) = 0 := by
    apply Subtype.ext
    have := hom_eval₂ q (RingHom.id v.integer) v.integer.subtype (⟨a, hav⟩ : v.integer)
    rw [RingHom.comp_id] at this
    show v.integer.subtype (q.eval (⟨a, hav⟩ : v.integer)) = 0
    rw [eval, this]
    exact ha2
  rw [← hq, eval_map, eval₂_at_apply, h0, map_zero]

theorem charP_residueField (p : ℕ) [hp : Fact p.Prime] (h : v (p : Eb) < 1) : CharP (residueField v) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (residue v), residue_eq_zero_iff]
  simpa using h

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
