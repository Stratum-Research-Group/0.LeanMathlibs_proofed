import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInAway
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem zpow_mem_of_inv_mem {S : Subalgebra k (RationalFunctionField K j)} {x : RationalFunctionField K j} (h1 : x ∈ S) (h2 : x⁻¹ ∈ S) (n : ℤ) : x ^ n ∈ S := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem h1 m
  | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact pow_mem h2 _

theorem laurentMonomial_mem_of_torusVar_mem {S : Subalgebra k (RationalFunctionField K j)} (h1 : ∀ i, torusVar i ∈ S) (h2 : ∀ i, (torusVar i)⁻¹ ∈ S) (l : Fin j → ℤ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial l ∈ S :=
  prod_mem fun i _ => zpow_mem_of_inv_mem (h1 i) (h2 i) (l i)

section
variable {A : Subalgebra k K}

theorem apply_mem_laurentExtension {φ : K →ₐ[k] RationalFunctionField K j} {x : K} (hx : x ∈ A) : φ x ∈ laurentExtension φ torusVar A :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))

theorem torusVar_mem_laurentExtension (φ : K →ₐ[k] RationalFunctionField K j) (i : Fin j) : torusVar i ∈ laurentExtension φ torusVar A :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem inv_torusVar_mem_laurentExtension (φ : K →ₐ[k] RationalFunctionField K j) (i : Fin j) : (torusVar i)⁻¹ ∈ laurentExtension φ torusVar A :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem laurentMonomial_mem_laurentExtension (φ : K →ₐ[k] RationalFunctionField K j) (l : Fin j → ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial l ∈ laurentExtension φ torusVar A :=
  laurentMonomial_mem_of_torusVar_mem (torusVar_mem_laurentExtension φ) (inv_torusVar_mem_laurentExtension φ) l

theorem laurentExtension_le {φ : K →ₐ[k] RationalFunctionField K j} {S : Subalgebra k (RationalFunctionField K j)} (h0 : ∀ x ∈ A, φ x ∈ S)
    (h1 : ∀ i, torusVar i ∈ S) (h2 : ∀ i, (torusVar i)⁻¹ ∈ S) : laurentExtension φ torusVar A ≤ S := by
  refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact h0 x hx
  · rintro _ ⟨i, rfl⟩; exact h1 i
  · rintro _ ⟨i, rfl⟩; exact h2 i
end

variable {R : Subalgebra k K}

theorem torusVar_mem_gaussPoint [IsLocalRing R] (i : Fin j) : torusVar i ∈ gaussPoint (j := j) R := by
  have := div_mem_gaussPoint (j := j) R (a := X i) (reduction_one_ne_zero R)
  rwa [evalPolynomial_X, map_one, div_one] at this

theorem inv_torusVar_mem_gaussPoint [IsLocalRing R] (i : Fin j) : (torusVar i)⁻¹ ∈ gaussPoint (j := j) R := by
  have := div_mem_gaussPoint (j := j) R (a := 1) (reduction_X_ne_zero R i)
  rwa [evalPolynomial_X, map_one, one_div] at this

theorem algebraMap_eq_evalPolynomial_div [IsLocalRing R] {x : K} (hx : x ∈ R) :
    algebraMap K (RationalFunctionField K j) x = evalPolynomial (j := j) R (C ⟨x, hx⟩) / evalPolynomial R 1 := by
  rw [map_one, div_one, evalPolynomial_C]

theorem laurentExtension_le_gaussPoint [IsLocalRing R] {A : Subalgebra k K} (hAR : A ≤ R) :
    laurentExtension (inclusionAlgHom (k := k)) torusVar A ≤ gaussPoint (j := j) R :=
  laurentExtension_le (fun x hx => by rw [inclusionAlgHom_apply, algebraMap_eq_evalPolynomial_div (hAR hx)]; exact div_mem_gaussPoint R (reduction_one_ne_zero R))
    torusVar_mem_gaussPoint inv_torusVar_mem_gaussPoint

theorem exists_isUnitIn_mul_evalPolynomial_mem_laurentExtension [IsLocalRing R] {A : Subalgebra k K} (hLoc : IsLocalizationOf A R) (a : MvPolynomial (Fin j) R) :
    ∃ s ∈ A, IsUnitIn R s ∧ algebraMap K (RationalFunctionField K j) s * evalPolynomial R a ∈ laurentExtension (inclusionAlgHom (k := k)) torusVar A := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨α, hα, β, hβ, hu, e⟩ := hLoc.2 r r.2
    refine ⟨β, hβ, hu, ?_⟩
    have e2 : algebraMap K (RationalFunctionField K j) β * evalPolynomial R (C r) = inclusionAlgHom (k := k) α := by
      rw [evalPolynomial_C, ← map_mul, e, inclusionAlgHom_apply]; congr 1; field_simp [hu.2.1]
    rw [e2]; exact apply_mem_laurentExtension hα
  | add p q hp hq =>
    obtain ⟨s1, h1, u1, m1⟩ := hp
    obtain ⟨s2, h2, u2, m2⟩ := hq
    refine ⟨s1 * s2, A.mul_mem h1 h2, isUnitIn_mul u1 u2, ?_⟩
    have e : algebraMap K (RationalFunctionField K j) (s1 * s2) * evalPolynomial R (p + q) =
        inclusionAlgHom (k := k) s2 * (algebraMap K (RationalFunctionField K j) s1 * evalPolynomial R p) +
          inclusionAlgHom (k := k) s1 * (algebraMap K (RationalFunctionField K j) s2 * evalPolynomial R q) := by
      rw [map_add, map_mul, inclusionAlgHom_apply, inclusionAlgHom_apply]; ring
    rw [e]; exact add_mem (mul_mem (apply_mem_laurentExtension h2) m1) (mul_mem (apply_mem_laurentExtension h1) m2)
  | mul_X p i hp =>
    obtain ⟨s, hs, u, m⟩ := hp
    refine ⟨s, hs, u, ?_⟩
    rw [map_mul, evalPolynomial_X, ← mul_assoc]; exact mul_mem m (torusVar_mem_laurentExtension _ i)

theorem gaussPoint_mem_spec (hB : ChartAxioms k) {A : Subalgebra k K} (hRA : R ∈ spec A) [IsLocalRing R] :
    gaussPoint (j := j) R ∈ spec (laurentExtension (inclusionAlgHom (k := k)) torusVar A) := by
  have hLoc := (hB.spec_iff.1 hRA).2
  rw [hB.spec_iff]
  refine ⟨isLocalSubalgebra_gaussPoint R, laurentExtension_le_gaussPoint hLoc.1, ?_⟩
  rintro _ ⟨a, b, hb, rfl⟩
  obtain ⟨sa, ha, ua, ma⟩ := exists_isUnitIn_mul_evalPolynomial_mem_laurentExtension hLoc a
  obtain ⟨sb, hb', ub, mb⟩ := exists_isUnitIn_mul_evalPolynomial_mem_laurentExtension hLoc b
  have hsa : algebraMap K (RationalFunctionField K j) sa ≠ 0 := (map_ne_zero _).2 ua.2.1
  have hsb : algebraMap K (RationalFunctionField K j) sb ≠ 0 := (map_ne_zero _).2 ub.2.1
  have hR2 : sa * sb ∈ R := R.mul_mem (hLoc.1 ha) (hLoc.1 hb')
  refine ⟨inclusionAlgHom (k := k) sb * (algebraMap K (RationalFunctionField K j) sa * evalPolynomial R a), mul_mem (apply_mem_laurentExtension hb') ma,
    inclusionAlgHom (k := k) sa * (algebraMap K (RationalFunctionField K j) sb * evalPolynomial R b), mul_mem (apply_mem_laurentExtension ha) mb, ?_, ?_⟩
  · have e : inclusionAlgHom (k := k) sa * (algebraMap K (RationalFunctionField K j) sb * evalPolynomial R b) = evalPolynomial R (C ⟨sa * sb, hR2⟩ * b) / evalPolynomial R 1 := by
      rw [map_one, div_one, map_mul, evalPolynomial_C, inclusionAlgHom_apply, map_mul]; ring
    rw [e]
    exact isUnitIn_gaussPoint_div R (by rw [map_mul]; exact mul_ne_zero (reduction_C_ne_zero R ((hB.isU_iff ⟨sa * sb, hR2⟩).1 (isUnitIn_mul ua ub))) hb)
      (reduction_one_ne_zero R)
  · rw [inclusionAlgHom_apply, inclusionAlgHom_apply, div_eq_div_iff (evalPolynomial_ne_zero_of_reduction_ne_zero R hb) (mul_ne_zero hsa (mul_ne_zero hsb (evalPolynomial_ne_zero_of_reduction_ne_zero R hb)))]
    ring

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
