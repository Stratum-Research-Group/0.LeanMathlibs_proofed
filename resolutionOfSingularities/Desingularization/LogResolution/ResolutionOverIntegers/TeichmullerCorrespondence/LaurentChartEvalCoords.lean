import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ComapBaseLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

noncomputable def unitVarsProd (R : Type*) [CommSemiring R] (e₁ e₂ : ℕ) : MvPolynomial (Fin (e₁ + e₂)) R :=
  ∏ i : Fin e₁, X (Fin.castAdd e₂ i)

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']
variable (Ach : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K')

def laurentChart : Subalgebra Λ K' := Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪
  {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})

theorem algebraMap_mem_laurentChart {a : K} (ha : a ∈ Ach) : algebraMap K K' a ∈ laurentChart Ach z :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)))

theorem var_mem_laurentChart (i : Fin (e₁ + e₂)) : z i ∈ laurentChart Ach z :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem inv_var_mem_laurentChart (i : Fin e₁) : (z (Fin.castAdd e₂ i))⁻¹ ∈ laurentChart Ach z :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def algebraMapLaurentChart : Ach →+* laurentChart Ach z :=
  ((algebraMap K K').comp (Ach.val : Ach →ₐ[Λ] K).toRingHom).codRestrict (laurentChart Ach z)
    (fun a => algebraMap_mem_laurentChart Ach z a.2)

theorem coe_algebraMapLaurentChart (a : Ach) : (algebraMapLaurentChart Ach z a : K') = algebraMap K K' (a : K) := rfl

noncomputable def evalCoordsInChart : MvPolynomial (Fin (e₁ + e₂)) Ach →+* laurentChart Ach z :=
  eval₂Hom (algebraMapLaurentChart Ach z) (fun i => ⟨z i, var_mem_laurentChart Ach z i⟩)

noncomputable def evalCoords : MvPolynomial (Fin (e₁ + e₂)) Ach →+* K' := (laurentChart Ach z).val.toRingHom.comp (evalCoordsInChart Ach z)

theorem evalCoords_eq_coe_evalCoordsInChart (F : MvPolynomial (Fin (e₁ + e₂)) Ach) : evalCoords Ach z F = (evalCoordsInChart Ach z F : K') := rfl

theorem evalCoords_C (a : Ach) : evalCoords Ach z (C a) = algebraMap K K' (a : K) := by
  rw [evalCoords_eq_coe_evalCoordsInChart, evalCoordsInChart, coe_eval₂Hom, eval₂_C]; rfl

theorem evalCoords_X (i : Fin (e₁ + e₂)) : evalCoords Ach z (X i) = z i := by
  rw [evalCoords_eq_coe_evalCoordsInChart, evalCoordsInChart, coe_eval₂Hom, eval₂_X]

theorem evalCoords_eq_aeval_map (F : MvPolynomial (Fin (e₁ + e₂)) Ach) :
    evalCoords Ach z F = aeval (R := K) z (MvPolynomial.map (Ach.val : Ach →ₐ[Λ] K).toRingHom F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [evalCoords_C, map_C, aeval_C]; rfl
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG]
  | mul_X F i hF => rw [map_mul, map_mul, map_mul, hF, evalCoords_X, map_X, aeval_X]

variable {Ach z}

theorem evalCoords_injective (hz : AlgebraicIndependent K z) : Function.Injective (evalCoords Ach z) := by
  intro F G h
  rw [evalCoords_eq_aeval_map, evalCoords_eq_aeval_map] at h
  exact MvPolynomial.map_injective _ Subtype.val_injective
    ((algebraicIndependent_iff_injective_aeval.1 hz) h)

theorem evalCoordsInChart_injective (hz : AlgebraicIndependent K z) : Function.Injective (evalCoordsInChart Ach z) :=
  fun F G h => evalCoords_injective hz (by rw [evalCoords_eq_coe_evalCoordsInChart, evalCoords_eq_coe_evalCoordsInChart, h])

theorem exists_mul_unitVarsProd_pow_eq_evalCoords (hz : AlgebraicIndependent K z) {x : K'} (hx : x ∈ laurentChart Ach z) :
    ∃ (n : ℕ) (F : MvPolynomial (Fin (e₁ + e₂)) Ach), x * evalCoords Ach z (unitVarsProd Ach e₁ e₂) ^ n = evalCoords Ach z F := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      exact ⟨0, C ⟨a, ha⟩, by rw [pow_zero, mul_one, evalCoords_C]; rfl⟩
    · exact ⟨0, X i, by rw [pow_zero, mul_one, evalCoords_X]⟩
    · refine ⟨1, ∏ j ∈ Finset.univ.erase i, X (Fin.castAdd e₂ j), ?_⟩
      rw [pow_one, unitVarsProd, map_prod, map_prod]
      simp only [evalCoords_X]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => z (Fin.castAdd e₂ j)) (Finset.mem_univ i),
        ← mul_assoc, inv_mul_cancel₀ (hz.ne_zero _), one_mul]
  | algebraMap r =>
    refine ⟨0, C (algebraMap Λ Ach r), ?_⟩
    rw [pow_zero, mul_one, evalCoords_C, IsScalarTower.algebraMap_apply Λ K K']
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨n, F, hF⟩ := hx
    obtain ⟨m, G, hG⟩ := hy
    refine ⟨n + m, F * unitVarsProd Ach e₁ e₂ ^ m + G * unitVarsProd Ach e₁ e₂ ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hF, ← hG]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, F, hF⟩ := hx
    obtain ⟨m, G, hG⟩ := hy
    refine ⟨n + m, F * G, ?_⟩
    rw [map_mul, ← hF, ← hG]; ring

theorem exists_mul_unitVarsProd_pow_eq_evalCoordsInChart (hz : AlgebraicIndependent K z) (c : laurentChart Ach z) :
    ∃ (n : ℕ) (F : MvPolynomial (Fin (e₁ + e₂)) Ach), c * evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂) ^ n = evalCoordsInChart Ach z F := by
  obtain ⟨n, F, h⟩ := exists_mul_unitVarsProd_pow_eq_evalCoords hz c.2
  exact ⟨n, F, Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow]; exact h)⟩

theorem isUnit_evalCoordsInChart_unitVarsProd (hz : AlgebraicIndependent K z) : IsUnit (evalCoordsInChart Ach z (unitVarsProd Ach e₁ e₂)) := by
  rw [unitVarsProd, map_prod]
  refine IsUnit.prod_univ_iff.2 (fun i => IsUnit.of_mul_eq_one ⟨_, inv_var_mem_laurentChart Ach z i⟩ (Subtype.ext ?_))
  rw [Subalgebra.coe_mul, Subalgebra.coe_one]
  change evalCoords Ach z (X _) * _ = 1
  rw [evalCoords_X]
  exact mul_inv_cancel₀ (hz.ne_zero _)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
