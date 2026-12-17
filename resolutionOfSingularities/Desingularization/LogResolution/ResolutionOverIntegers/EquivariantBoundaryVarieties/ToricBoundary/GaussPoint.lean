import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.CoactionRationalFunctions
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum IsLocalRing
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

section
variable (R : Subalgebra k K)

noncomputable def evalPolynomial : MvPolynomial (Fin j) R →+* RationalFunctionField K j :=
  eval₂Hom ((algebraMap K (RationalFunctionField K j)).comp (algebraMap R K)) torusVar

theorem evalPolynomial_eq_algebraMap_map (a : MvPolynomial (Fin j) R) :
    evalPolynomial R a = algebraMap _ (RationalFunctionField K j) (MvPolynomial.map (algebraMap R K) a) := by
  have : evalPolynomial (j := j) R = (algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j)).comp
      (MvPolynomial.map (algebraMap R K)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [evalPolynomial, eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, map_C]; rfl
    · intro i; rw [evalPolynomial, eval₂Hom_X', RingHom.comp_apply, map_X]; rfl
  exact RingHom.congr_fun this a

theorem evalPolynomial_injective : Function.Injective (evalPolynomial (j := j) R) := by
  intro a b h
  rw [evalPolynomial_eq_algebraMap_map, evalPolynomial_eq_algebraMap_map] at h
  exact MvPolynomial.map_injective _ Subtype.val_injective
    (IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j) h)

theorem evalPolynomial_C (r : R) : evalPolynomial (j := j) R (C r) = algebraMap K (RationalFunctionField K j) (r : K) := by
  rw [evalPolynomial, eval₂Hom_C]; rfl

theorem evalPolynomial_X (i : Fin j) : evalPolynomial (j := j) R (X i) = torusVar i := by rw [evalPolynomial, eval₂Hom_X']

variable [IsLocalRing R]

noncomputable def reduction : MvPolynomial (Fin j) R →+* MvPolynomial (Fin j) (ResidueField R) :=
  MvPolynomial.map (residue R)

theorem evalPolynomial_ne_zero_of_reduction_ne_zero {b : MvPolynomial (Fin j) R} (hb : reduction R b ≠ 0) : evalPolynomial R b ≠ 0 := by
  intro h; apply hb
  rw [(map_eq_zero_iff _ (evalPolynomial_injective R)).1 h, map_zero]

noncomputable def gaussPoint : Subalgebra k (RationalFunctionField K j) where
  carrier := {x | ∃ a b : MvPolynomial (Fin j) R, reduction R b ≠ 0 ∧ x = evalPolynomial R a / evalPolynomial R b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    exact ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    exact ⟨a * d + b * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, by
      rw [div_add_div _ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R hb) (evalPolynomial_ne_zero_of_reduction_ne_zero R hd), map_add, map_mul, map_mul, map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  algebraMap_mem' c := ⟨C (algebraMap k R c), 1, by rw [map_one]; exact one_ne_zero, by
    rw [map_one, div_one, evalPolynomial_C, IsScalarTower.algebraMap_apply k K (RationalFunctionField K j)]; rfl⟩

theorem div_mem_gaussPoint {a b : MvPolynomial (Fin j) R} (hb : reduction R b ≠ 0) : evalPolynomial R a / evalPolynomial R b ∈ gaussPoint R :=
  ⟨a, b, hb, rfl⟩

theorem isUnitIn_gaussPoint_div {a b : MvPolynomial (Fin j) R} (ha : reduction R a ≠ 0) (hb : reduction R b ≠ 0) :
    IsUnitIn (gaussPoint R) (evalPolynomial R a / evalPolynomial R b) :=
  ⟨div_mem_gaussPoint R hb, div_ne_zero (evalPolynomial_ne_zero_of_reduction_ne_zero R ha) (evalPolynomial_ne_zero_of_reduction_ne_zero R hb), by rw [inv_div]; exact div_mem_gaussPoint R ha⟩

theorem div_mem_nonUnitsIn_gaussPoint {a b : MvPolynomial (Fin j) R} (ha : reduction R a = 0) (hb : reduction R b ≠ 0) :
    evalPolynomial R a / evalPolynomial R b ∈ nonUnitsIn (gaussPoint R) := by
  refine ⟨div_mem_gaussPoint R hb, fun ⟨_, hx0, hinv⟩ => ?_⟩
  obtain ⟨c, d, hd, e⟩ := hinv
  have hb' := evalPolynomial_ne_zero_of_reduction_ne_zero R hb
  have hd' := evalPolynomial_ne_zero_of_reduction_ne_zero R hd
  have ha' : evalPolynomial R a ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have e2 : evalPolynomial R (a * c) = evalPolynomial R (b * d) := by
    rw [inv_div, div_eq_div_iff ha' hd'] at e
    rw [map_mul, map_mul, e]; ring
  have e3 := congrArg (reduction R) (evalPolynomial_injective R e2)
  rw [map_mul, map_mul, ha, zero_mul] at e3
  exact mul_ne_zero hb hd e3.symm

theorem isLocalSubalgebra_gaussPoint : IsLocalSubalgebra (gaussPoint (j := j) R) := by
  rintro _ ⟨a, b, hb, rfl⟩
  by_cases ha : reduction R a = 0
  · right
    have e : (1 : RationalFunctionField K j) - evalPolynomial R a / evalPolynomial R b = evalPolynomial R (b - a) / evalPolynomial R b := by
      rw [map_sub, sub_div, div_self (evalPolynomial_ne_zero_of_reduction_ne_zero R hb)]
    rw [e]; exact isUnitIn_gaussPoint_div R (by rw [map_sub, ha, sub_zero]; exact hb) hb
  · left; exact isUnitIn_gaussPoint_div R ha hb

theorem reduction_C_ne_zero {r : R} (hr : IsUnit r) : reduction (j := j) R (C r) ≠ 0 := by
  rw [reduction, map_C, Ne, C_eq_zero]
  exact (residue_ne_zero_iff_isUnit r).2 hr

theorem reduction_X_ne_zero (i : Fin j) : reduction (j := j) R (X i) ≠ 0 := by
  rw [reduction, map_X]; exact X_ne_zero i

theorem reduction_one_ne_zero : reduction (j := j) R 1 ≠ 0 := by rw [map_one]; exact one_ne_zero

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
