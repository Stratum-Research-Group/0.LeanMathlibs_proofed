import Desingularization.LogResolution.AdditivePolynomials.LocalizationClosureOrthonormalPBasis
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitBall (S : Subring P) : Subring S where
  carrier := {x | ‖(x : P)‖ ≤ 1}
  mul_mem' := by
    intro x y hx hy
    show ‖(x : P) * (y : P)‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by show ‖(1 : P)‖ ≤ 1; simp
  add_mem' := by
    intro x y hx hy
    show ‖(x : P) + (y : P)‖ ≤ 1
    exact (norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by show ‖(0 : P)‖ ≤ 1; simp
  neg_mem' := by
    intro x hx
    show ‖-(x : P)‖ ≤ 1
    rw [norm_neg]; exact hx

def openUnitBallIdeal (S : Subring P) : Ideal (unitBall S) where
  carrier := {x | ‖((x : S) : P)‖ < 1}
  add_mem' := by
    intro x y hx hy
    show ‖((x : S) : P) + ((y : S) : P)‖ < 1
    exact (norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := by show ‖(0 : P)‖ < 1; simp
  smul_mem' := by
    intro c x hx
    show ‖((c : S) : P) * ((x : S) : P)‖ < 1
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt hx

lemma mem_openUnitBallIdeal_iff {S : Subring P} (x : unitBall S) : x ∈ openUnitBallIdeal S ↔ ‖((x : S) : P)‖ < 1 := Iff.rfl

lemma mk_eq_mk_iff_norm_sub_lt_one {S : Subring P} (x y : unitBall S) :
    Ideal.Quotient.mk (openUnitBallIdeal S) x = Ideal.Quotient.mk (openUnitBallIdeal S) y ↔ ‖((x : S) : P) - ((y : S) : P)‖ < 1 :=
  Ideal.Quotient.eq

lemma mk_eq_zero_iff_norm_lt_one {S : Subring P} (x : unitBall S) :
    Ideal.Quotient.mk (openUnitBallIdeal S) x = 0 ↔ ‖((x : S) : P)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

instance instIsPrimeOpenUnitBallIdeal (S : Subring P) : (openUnitBallIdeal S).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one, mem_openUnitBallIdeal_iff]
    show ¬ ‖(1 : P)‖ < 1
    simp
  mem_or_mem' := by
    intro x y hxy
    rw [mem_openUnitBallIdeal_iff, mem_openUnitBallIdeal_iff]
    rw [mem_openUnitBallIdeal_iff] at hxy
    change ‖((x : S) : P) * ((y : S) : P)‖ < 1 at hxy
    by_contra h
    push Not at h
    rw [norm_mul] at hxy
    nlinarith [h.1, h.2]

instance instIsMaximalOpenUnitBallIdeal (K' : Subfield P) : (openUnitBallIdeal K'.toSubring).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨(instIsPrimeOpenUnitBallIdeal _).ne_top' ∘ fun h => (Ideal.eq_top_iff_one _).mpr h, fun J x hLe hx hxJ => ?_⟩
  rw [mem_openUnitBallIdeal_iff] at hx
  have hx1 : ‖((x : K'.toSubring) : P)‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
  have hx0 : ((x : K'.toSubring) : P) ≠ 0 := by
    intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
  let y : unitBall K'.toSubring := ⟨⟨((x : K'.toSubring) : P)⁻¹, K'.inv_mem (x : K'.toSubring).2⟩,
    show ‖((x : K'.toSubring) : P)⁻¹‖ ≤ 1 by rw [norm_inv, hx1, inv_one]⟩
  have : y * x = 1 := Subtype.ext (Subtype.ext (inv_mul_cancel₀ hx0))
  rw [← this]; exact J.mul_mem_left y hxJ
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
