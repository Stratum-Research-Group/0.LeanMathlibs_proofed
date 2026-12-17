import Desingularization.LogResolution.StableChartRefinement.MovedPoint
import Desingularization.LogResolution.ValuationCharts.Monomials
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace RingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem norm_apply_eq_of_isMonomial_of_isInUnitBall {π : C.R →ₐ[k] Ω} (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, hw, a, hga⟩ := hf
  let pos : Fin C.r → ℕ := fun i => (a i).toNat
  let neg : Fin C.r → ℕ := fun i => (-a i).toNat
  let X : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  let E : C.R := ⟨e, he⟩
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hkey : (f : Ω) * ∏ i, C.x i ^ neg i = e * ∏ i, C.x i ^ pos i := by
    rw [hga, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a i)
    simp only [pos, neg]; omega
  have hkeyR : f * ∏ i, X i ^ neg i = E * ∏ i, X i ^ pos i := by
    apply Subtype.ext
    push_cast
    exact hkey
  have hπk := congrArg π hkeyR
  simp only [map_mul, map_prod, map_pow] at hπk
  have hXn : ∀ i, ‖π (X i)‖ = ‖C.x i‖ := fun i => (norm_sub_lt_and_norm_eq_of_isInUnitBall C hπ i (X i) rfl).2
  have hE1 : ‖(e : Ω)‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hπE : ‖π E‖ = 1 := by
    have h1 : ‖π E - E‖ < 1 := norm_sub_lt_one_of_isInUnitBall hπ E
    have : π E = (π E - E) + E := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [show ((E : C.R) : Ω) = e from rfl, hE1]; exact ne_of_lt h1)]
    rw [show ((E : C.R) : Ω) = e from rfl, hE1]; exact max_eq_right h1.le
  have n1 := congrArg norm hπk
  have n2 := congrArg norm hkey
  simp only [norm_mul, norm_prod, norm_pow, hXn, hπE, hE1] at n1 n2
  have hP : ∏ i, ‖C.x i‖ ^ neg i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 i)))
  exact mul_right_cancel₀ hP (n1.trans n2.symm)

end RingFormIffBallForm
end Desingularization.LogResolution.PushedBall
