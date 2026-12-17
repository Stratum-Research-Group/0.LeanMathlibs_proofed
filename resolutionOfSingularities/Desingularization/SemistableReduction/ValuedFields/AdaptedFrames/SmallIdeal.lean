import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LocalRingLocalization
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def ball (S : Subring P) : Subring S where
  carrier := {x | ‖(x : P)‖ ≤ 1}
  mul_mem' := by
    intro x y hx hy
    show ‖(x : P) * (y : P)‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by show ‖(1 : P)‖ ≤ 1; simp
  add_mem' := by
    intro x y hx hy
    show ‖(x : P) + (y : P)‖ ≤ 1
    exact (norm_add _ _).trans (max_le hx hy)
  zero_mem' := by show ‖(0 : P)‖ ≤ 1; simp
  neg_mem' := by
    intro x hx
    show ‖-(x : P)‖ ≤ 1
    rw [norm_neg]; exact hx

def smallIdeal (S : Subring P) : Ideal (ball S) where
  carrier := {x | ‖((x : S) : P)‖ < 1}
  add_mem' := by
    intro x y hx hy
    show ‖((x : S) : P) + ((y : S) : P)‖ < 1
    exact (norm_add _ _).trans_lt (max_lt hx hy)
  zero_mem' := by show ‖(0 : P)‖ < 1; simp
  smul_mem' := by
    intro c x hx
    show ‖((c : S) : P) * ((x : S) : P)‖ < 1
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt hx

lemma mem_small {S : Subring P} (x : ball S) : x ∈ smallIdeal S ↔ ‖((x : S) : P)‖ < 1 := Iff.rfl

lemma mk_eq_iff {S : Subring P} (x y : ball S) :
    Ideal.Quotient.mk (smallIdeal S) x = Ideal.Quotient.mk (smallIdeal S) y ↔ ‖((x : S) : P) - ((y : S) : P)‖ < 1 :=
  Ideal.Quotient.eq

lemma mk_eq_zero_iff {S : Subring P} (x : ball S) :
    Ideal.Quotient.mk (smallIdeal S) x = 0 ↔ ‖((x : S) : P)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

instance instIsPrimeSmallIdeal (S : Subring P) : (smallIdeal S).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one, mem_small]
    show ¬ ‖(1 : P)‖ < 1
    simp
  mem_or_mem' := by
    intro x y hxy
    rw [mem_small, mem_small]
    rw [mem_small] at hxy
    change ‖((x : S) : P) * ((y : S) : P)‖ < 1 at hxy
    by_contra h
    push Not at h
    rw [norm_mul] at hxy
    nlinarith [h.1, h.2]

instance instIsMaximalSmallIdeal (K' : Subfield P) : (smallIdeal K'.toSubring).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨(instIsPrimeSmallIdeal _).ne_top' ∘ fun h => (Ideal.eq_top_iff_one _).mpr h, fun J x hLe hx hxJ => ?_⟩
  rw [mem_small] at hx
  have hx1 : ‖((x : K'.toSubring) : P)‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
  have hx0 : ((x : K'.toSubring) : P) ≠ 0 := by
    intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
  let y : ball K'.toSubring := ⟨⟨((x : K'.toSubring) : P)⁻¹, K'.inv_mem (x : K'.toSubring).2⟩,
    show ‖((x : K'.toSubring) : P)⁻¹‖ ≤ 1 by rw [norm_inv, hx1, inv_one]⟩
  have : y * x = 1 := Subtype.ext (Subtype.ext (inv_mul_cancel₀ hx0))
  rw [← this]; exact J.mul_mem_left y hxJ
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
