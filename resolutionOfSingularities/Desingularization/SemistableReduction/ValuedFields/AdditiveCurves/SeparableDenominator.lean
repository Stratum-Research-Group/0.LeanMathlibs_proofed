import Mathlib
open Module

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IntegralDegreeBound

theorem separable_denominator {R K E : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
    [Field E] [Algebra R K] [IsFractionRing R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ (β : Basis (Fin (finrank K E)) K E) (D : R), D ≠ 0 ∧
      ∀ y : E, IsIntegral R y → ∀ k, ∃ z : R, algebraMap R K z = algebraMap R K D * β.repr y k := by
  classical
  set β0 := Module.finBasis K E
  obtain ⟨r, hr0, hr⟩ := exists_integral_multiples R K (Finset.univ.image β0)
  have hw : ∀ _i : Fin (finrank K E), IsUnit (algebraMap R K r) := fun _ =>
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hr0)
  set β := β0.isUnitSMul hw
  have hβ : ∀ i, IsIntegral R (β i) := by
    intro i
    rw [Basis.isUnitSMul_apply, algebraMap_smul]
    exact hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  set B := Algebra.traceForm K E
  have hB := traceForm_nondegenerate K E
  set βd := B.dualBasis hB β
  obtain ⟨⟨D, hD⟩, hDint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    (Finset.univ : Finset (Fin (finrank K E) × Fin (finrank K E)))
    (fun lk => β.repr (βd lk.1) lk.2)
  refine ⟨β, D, nonZeroDivisors.ne_zero hD, fun y hy k => ?_⟩
  have ht : ∀ l, ∃ t : R, algebraMap R K t = βd.repr y l := by
    intro l
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
    exact IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (hy.mul (hβ l)))
  choose t ht using ht
  have hs : ∀ l, ∃ s : R, algebraMap R K s = algebraMap R K D * β.repr (βd l) k := by
    intro l
    obtain ⟨s, hs⟩ := hDint (l, k) (Finset.mem_univ _)
    exact ⟨s, by rw [hs, Algebra.smul_def]⟩
  choose s hs using hs
  have hy' : β.repr y k = ∑ l, βd.repr y l * β.repr (βd l) k := by
    have h := congrArg (fun z => β.repr z k) (βd.sum_repr y)
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h
    exact h.symm
  refine ⟨∑ l, t l * s l, ?_⟩
  rw [hy', Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ht, hs]
  ring

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IntegralDegreeBound
