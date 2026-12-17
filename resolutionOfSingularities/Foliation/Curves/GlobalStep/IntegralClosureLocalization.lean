import Foliation.Curves.GlobalStep.KummerLocalFlatnessStatement
import Foliation.Curves.GlobalStep.GaloisDescentIntegral
import Foliation.Compat.Algebra.LocalizationAndDomination
import Foliation.Compat.Families.PointsOfLocalization

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

set_option linter.style.haveILetI false

theorem finset_prod_eq_prod_equivFin {M : Type*} [CommMonoid M] {r : ℕ} (s : Finset (Fin r)) (f : Fin r → M) :
    ∏ i ∈ s, f i = ∏ j : Fin s.card, f (s.equivFin.symm j) := by
  rw [← Finset.prod_coe_sort, ← Equiv.prod_comp s.equivFin.symm]

theorem finset_sum_eq_sum_equivFin {M : Type*} [AddCommMonoid M] {r : ℕ} (s : Finset (Fin r)) (f : Fin r → M) :
    ∑ i ∈ s, f i = ∑ j : Fin s.card, f (s.equivFin.symm j) := by
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp s.equivFin.symm]

theorem zpow_mem_of_mem_of_inv_mem {k E : Type*} [Field k] [Field E] [Algebra k E] {A : Subalgebra k E} {x : E} (h : x ∈ A)
    (h' : x⁻¹ ∈ A) : ∀ z : ℤ, x ^ z ∈ A
  | (z : ℕ) => by rw [zpow_natCast]; exact pow_mem h z
  | Int.negSucc z => by rw [zpow_negSucc, ← inv_pow]; exact pow_mem h' _

section Ocl
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (y : Subalgebra k K)
  (E : Type u) [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E]

theorem isScalarTower_subalgebra : IsScalarTower k y E := IsScalarTower.of_algebraMap_eq (fun c => by
  rw [IsScalarTower.algebraMap_apply k K E]; rfl)

attribute [local instance] isScalarTower_subalgebra

def integralClosureSubalgebra : Subalgebra k E := (integralClosure y E).restrictScalars k

theorem mem_integralClosureSubalgebra {x : E} : x ∈ integralClosureSubalgebra y E ↔ IsIntegral y x := by
  simp [integralClosureSubalgebra, mem_integralClosure_iff]

theorem coe_integralClosureSubalgebra : (integralClosureSubalgebra y E : Set E) = integralClosureSet (L := E) y := by
  ext x
  rw [SetLike.mem_coe, mem_integralClosureSubalgebra, ← integralClosureInField_eq_Ocl, mem_integralClosureInField_iff_isIntegral]

theorem exists_mul_eq_of_integralClosureSubalgebra [IsFractionRing y K] [Algebra.IsAlgebraic K E] (z : E) :
    ∃ a b : E, a ∈ integralClosureSubalgebra y E ∧ b ∈ integralClosureSubalgebra y E ∧ b ≠ 0 ∧ z * b = a := by
  have hz : IsAlgebraic y z := (IsFractionRing.isAlgebraic_iff y K E).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hint⟩ := hz.exists_integral_multiple
  refine ⟨d • z, algebraMap y E d, (mem_integralClosureSubalgebra y E).2 hint, (mem_integralClosureSubalgebra y E).2 isIntegral_algebraMap, ?_,
    by rw [Algebra.smul_def, mul_comm]⟩
  rw [IsScalarTower.algebraMap_apply y K E]
  intro h
  rw [map_eq_zero_iff _ (algebraMap K E).injective] at h
  exact hd (IsFractionRing.injective y K (by rw [h, map_zero]))

end Ocl

section Int
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] (y : Subalgebra k K) (F : IntermediateField K L)

attribute [local instance] isScalarTower_subalgebra

theorem isIntegral_coe_intermediateField_iff (x : F) : IsIntegral y (x : L) ↔ IsIntegral y x := by
  have : IsScalarTower y F L := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply y K F, IsScalarTower.algebraMap_apply y K L]; rfl)
  exact isIntegral_algHom_iff (IsScalarTower.toAlgHom y F L) (algebraMap F L).injective

theorem mem_integralClosureSubalgebra_coe_iff (x : F) : (x : L) ∈ integralClosureSubalgebra y L ↔ x ∈ integralClosureSubalgebra y F := by
  rw [mem_integralClosureSubalgebra, mem_integralClosureSubalgebra, isIntegral_coe_intermediateField_iff]

end Int

section Max
variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra K E] [Algebra k E]
  [IsScalarTower k K E] (y : Subalgebra k K) (Ot : Subalgebra k E) (hOt : (Ot : Set E) = integralClosureSet (L := E) y)
include hOt

theorem algebra_isIntegral_baseToIntegralClosure : letI := (baseToIntegralClosure y Ot hOt).toAlgebra; Algebra.IsIntegral y Ot := by
  letI := (baseToIntegralClosure y Ot hOt).toAlgebra
  refine ⟨fun x => ?_⟩
  have hx : IsIntegral y (x : E) := by
    rw [← mem_integralClosureInField_iff_isIntegral, integralClosureInField_eq_Ocl, ← hOt]; exact x.2
  let f : Ot →ₐ[y] E :=
    { Ot.val with commutes' := fun r => rfl }
  exact (isIntegral_algHom_iff f Subtype.val_injective).1 hx

theorem isMaximal_iff_comap_baseToIntegralClosure_eq_maximalIdeal [IsLocalRing y] (P : Ideal Ot) [P.IsPrime] :
    P.IsMaximal ↔ P.comap (baseToIntegralClosure y Ot hOt) = IsLocalRing.maximalIdeal y := by
  letI := (baseToIntegralClosure y Ot hOt).toAlgebra
  haveI := algebra_isIntegral_baseToIntegralClosure y Ot hOt
  constructor
  · intro hP
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under y P)
  · intro h
    have : (P.comap (algebraMap y Ot)).IsMaximal := by
      show (P.comap (baseToIntegralClosure y Ot hOt)).IsMaximal
      rw [h]; exact IsLocalRing.maximalIdeal.isMaximal y
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under P this

end Max

section Loc
variable {k E : Type u} [Field k] [Field E] [Algebra k E] (A : Subalgebra k E) (p : Ideal A)

theorem mem_localizationAt_of_mem {x : E} (hx : x ∈ A) : x ∈ localizationAt A p := Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {b : A} (hb : b ∉ p) : (b : E)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem isNonunitIn_localizationAt_of_mem (hp : p.IsPrime) {a : A} (ha : a ∈ p) : IsNonunitIn (localizationAt A p : Set E) (a : E) := by
  by_cases h0 : (a : E) = 0
  · exact Or.inl h0
  refine Or.inr fun h => ?_
  obtain ⟨b, c, hc, hbc⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hp).1 h
  have hc0 : (c : E) ≠ 0 := by
    intro h'; apply hc; rw [show c = 0 from Subtype.ext h']; exact p.zero_mem
  have : (c : E) = (a : E) * b := by
    field_simp at hbc
    linear_combination hbc
  have : c = a * b := Subtype.ext this
  exact hc (this ▸ p.mul_mem_right b ha)

end Loc

end Foliation.Curves.GlobalStep
