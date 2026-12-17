import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NegDegreeBound
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationInvariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (G : TorusGrading k K j)

theorem coe_coactionAlgHom : ((coactionAlgHom G : K →ₐ[k] RationalFunctionField K j) : K →+* RationalFunctionField K j) = coaction G := rfl

theorem coaction_comp_algebraMap : (coaction G).comp (algebraMap (HomogeneousDirectSum G) K) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.coaction G := RingHom.ext fun r => coaction_coeRingHom G r

theorem eq_zero_of_eval₂_coaction (q : MvPolynomial (Fin j) K) (hq : q.eval₂ (coaction G) torusVar = 0) : q = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (HomogeneousDirectSum G)) (S := K) q.coeffs
  have hb0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom G (b : HomogeneousDirectSum G) ≠ 0 :=
    (map_ne_zero_iff _ (coeRingHom_injective G)).2 (nonZeroDivisors.ne_zero b.2)
  set q' := C (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom G (b : HomogeneousDirectSum G)) * q with hq'
  have hr : ∀ m, q'.coeff m ∈ Set.range (algebraMap (HomogeneousDirectSum G) K) := by
    intro m
    rw [hq', coeff_C_mul]
    by_cases h0 : q.coeff m = 0
    · rw [h0, mul_zero]; exact ⟨0, map_zero _⟩
    · obtain ⟨r, hr⟩ := hb _ (coeff_mem_coeffs m h0)
      refine ⟨r, ?_⟩
      rw [hr, Algebra.smul_def]; rfl
  obtain ⟨q0, hq0⟩ := exists_map_eq_of_coeff_mem_range (HomogeneousDirectSum G) q' hr
  have h0 : q0.eval₂ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.coaction G) torusVar = 0 := by
    rw [← coaction_comp_algebraMap G, ← eval₂_map, hq0, hq', eval₂_mul, eval₂_C, hq, mul_zero]
  have := eq_zero_of_eval₂_coaction_homogeneousDirectSum G q0 h0
  rw [this, _root_.map_zero, hq'] at hq0
  rcases mul_eq_zero.1 hq0.symm with h | h
  · exact absurd (C_eq_zero.1 h) hb0
  · exact h

noncomputable def coactionRationalFunctions : Subfield (RationalFunctionField K j) where
  carrier := {x | ∃ a b : MvPolynomial (Fin j) K, eval₂Hom (coaction G) torusVar b ≠ 0 ∧
    x = eval₂Hom (coaction G) torusVar a / eval₂Hom (coaction G) torusVar b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    exact ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    exact ⟨a * d + b * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, by
      rw [div_add_div _ _ hb hd, map_add, map_mul, map_mul, map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    by_cases ha : eval₂Hom (coaction G) torusVar a = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [ha, zero_div, inv_zero, map_zero, zero_div]⟩
    · exact ⟨b, a, ha, by rw [inv_div]⟩

theorem torusVar_mem_coactionRationalFunctions (i : Fin j) : torusVar i ∈ coactionRationalFunctions G :=
  ⟨X i, 1, by rw [map_one]; exact one_ne_zero, by rw [eval₂Hom_X', map_one, div_one]⟩

theorem coaction_mem_coactionRationalFunctions (x : K) : coaction G x ∈ coactionRationalFunctions G :=
  ⟨C x, 1, by rw [map_one]; exact one_ne_zero, by rw [eval₂Hom_C, map_one, div_one]⟩

theorem laurentMonomial_mem_coactionRationalFunctions (l : Fin j → ℤ) : laurentMonomial l ∈ coactionRationalFunctions G :=
  Subfield.prod_mem _ fun i _ => Subfield.zpow_mem _ (torusVar_mem_coactionRationalFunctions G i) _

theorem algebraMap_mem_coactionRationalFunctions_of_mem_piece {l : Fin j → ℤ} {y : K} (hy : y ∈ G.pc l) : algebraMap K (RationalFunctionField K j) y ∈ coactionRationalFunctions G := by
  have e : algebraMap K (RationalFunctionField K j) y = coaction G y * laurentMonomial (-l) := by
    rw [coaction_of_mem_piece G hy, mul_assoc, ← laurentMonomial_add, add_neg_cancel, laurentMonomial_zero, mul_one]
  rw [e]
  exact Subfield.mul_mem _ (coaction_mem_coactionRationalFunctions G y) (laurentMonomial_mem_coactionRationalFunctions G _)

theorem algebraMap_coeRingHom_mem_coactionRationalFunctions (r : HomogeneousDirectSum G) : algebraMap K (RationalFunctionField K j) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom G r) ∈ coactionRationalFunctions G := by
  induction r using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact Subfield.zero_mem _
  | of l y => rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom_of]; exact algebraMap_mem_coactionRationalFunctions_of_mem_piece G y.2
  | add x y hx hy => rw [map_add, map_add]; exact Subfield.add_mem _ hx hy

theorem algebraMap_mem_coactionRationalFunctions (x : K) : algebraMap K (RationalFunctionField K j) x ∈ coactionRationalFunctions G := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := HomogeneousDirectSum G) x
  rw [map_div₀]
  exact Subfield.div_mem _ (algebraMap_coeRingHom_mem_coactionRationalFunctions G a) (algebraMap_coeRingHom_mem_coactionRationalFunctions G b)

theorem algebraMap_mvPolynomial_mem_coactionRationalFunctions (P : MvPolynomial (Fin j) K) : algebraMap _ (RationalFunctionField K j) P ∈ coactionRationalFunctions G := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [← algebraMap_apply_eq_algebraMap_C]; exact algebraMap_mem_coactionRationalFunctions G a
  | add p q hp hq => rw [map_add]; exact Subfield.add_mem _ hp hq
  | mul_X p i hp => rw [map_mul]; exact Subfield.mul_mem _ hp (torusVar_mem_coactionRationalFunctions G i)

theorem mem_coactionRationalFunctions (x : RationalFunctionField K j) : x ∈ coactionRationalFunctions G := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin j) K) x
  exact Subfield.div_mem _ (algebraMap_mvPolynomial_mem_coactionRationalFunctions G a) (algebraMap_mvPolynomial_mem_coactionRationalFunctions G b)

theorem isRationalFunctionExtension_coactionAlgHom : IsRationalFunctionExtension (coactionAlgHom G) torusVar := by
  refine ⟨torusVar_ne_zero, fun q hq => eq_zero_of_eval₂_coaction G q hq, fun x => ?_⟩
  obtain ⟨a, b, hb, e⟩ := mem_coactionRationalFunctions G x
  exact ⟨a, b, hb, e⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
