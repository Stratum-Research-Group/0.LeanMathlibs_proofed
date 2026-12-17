import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.EtaleCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_mem_nonUnitsIn_of_mem_sq {R : Subalgebra k K} (hN : spanIn R (nonUnitsIn R) = nonUnitsIn R) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K)
    (hD : ∀ g ∈ R, D g ∈ R) {x : K}
    (hx : x ∈ ((Submodule.span R (nonUnitsIn R) * Submodule.span R (nonUnitsIn R) : Submodule R K) : Set K)) :
    D x ∈ nonUnitsIn R := by
  have hN' : ∀ z, z ∈ Submodule.span R (nonUnitsIn R) ↔ z ∈ nonUnitsIn R := fun z => Set.ext_iff.1 hN z
  have hsm : ∀ f ∈ R, ∀ g ∈ nonUnitsIn R, f * g ∈ nonUnitsIn R := by
    intro f hf g hg
    rw [← hN'] at hg ⊢
    have h := Submodule.smul_mem _ (⟨f, hf⟩ : R) hg
    simpa [Subalgebra.smul_def] using h
  refine Submodule.mul_induction_on (C := fun x => D x ∈ nonUnitsIn R) hx ?_ ?_
  · intro f hf g hg
    rw [hN'] at hf hg
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hN']
    refine Submodule.add_mem _ ((hN' _).2 ?_) ((hN' _).2 ?_)
    · rw [mul_comm]
      exact hsm _ (hD g hg.1) _ hf
    · rw [mul_comm]
      exact hsm _ (hD f hf.1) _ hg
  · intro a b ha hb
    rw [map_add, ← hN']
    exact Submodule.add_mem _ ((hN' _).2 ha) ((hN' _).2 hb)

theorem coeffs_mem_nonUnitsIn_of_linearCombination_mem_sq (hGC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartTaylorMapExistsUnique k) {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hR : IsPoint R) (hC : IsSimpleNormalCrossings C) (a : Fin C.r → K) (b : Fin C.c → K) (ha : ∀ i, a i ∈ R)
    (hb : ∀ l, b l ∈ R)
    (hx : ∑ i, a i * C.e i + ∑ l, b l * C.y l ∈
      ((Submodule.span R (nonUnitsIn R) * Submodule.span R (nonUnitsIn R) : Submodule R K) : Set K)) :
    (∀ i, a i ∈ nonUnitsIn R) ∧ ∀ l, b l ∈ nonUnitsIn R := by
  have hB := subalgebraSpec_properties k
  have hloc := (hB.pt hR).1
  have hN := hB.nonU_add hloc
  have hN' : ∀ z, z ∈ Submodule.span R (nonUnitsIn R) ↔ z ∈ nonUnitsIn R := fun z => Set.ext_iff.1 hN z
  obtain ⟨D, -, hDR, hDt, -⟩ := exists_isEtaleCoordinates_allCoords hGC hLogChartTaylorMapExistsUnique C hR hC
  let κ : Fin (C.r + C.c + C.d) → K := Fin.append (Fin.append a b) 0
  have hκR : ∀ m, κ m ∈ R := by
    intro m
    induction m using Fin.addCases with
    | left j =>
      simp only [κ, Fin.append_left]
      induction j using Fin.addCases with
      | left i => simp only [Fin.append_left]; exact ha i
      | right l => simp only [Fin.append_right]; exact hb l
    | right l => simp only [κ, Fin.append_right, Pi.zero_apply]; exact R.zero_mem
  have hsum : ∑ i, a i * C.e i + ∑ l, b l * C.y l = ∑ m, κ m * allCoords C m := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp [κ, allCoords, Fin.append_left, Fin.append_right]
  have hsm : ∀ f ∈ R, ∀ g ∈ nonUnitsIn R, f * g ∈ nonUnitsIn R := by
    intro f hf g hg
    rw [← hN'] at hg ⊢
    have h := Submodule.smul_mem _ (⟨f, hf⟩ : R) hg
    simpa [Subalgebra.smul_def] using h
  have key : ∀ l, κ l ∈ nonUnitsIn R := by
    intro l
    have h1 := derivation_mem_nonUnitsIn_of_mem_sq hN (D l) (hDR l) hx
    rw [hsum, map_sum] at h1
    have h2 : ∑ m, D l (κ m * allCoords C m) = κ l + ∑ m, allCoords C m * D l (κ m) := by
      simp only [Derivation.leibniz, smul_eq_mul, hDt, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      try ring
    have h3 : ∑ m, allCoords C m * D l (κ m) ∈ nonUnitsIn R := by
      rw [← hN']
      refine Submodule.sum_mem _ fun m _ => (hN' _).2 ?_
      induction m using Fin.addCases with
      | left j =>
        rw [mul_comm]
        refine hsm _ (hDR l _ (hκR _)) _ ?_
        simp only [allCoords, Fin.append_left]
        induction j using Fin.addCases with
        | left i => simp only [Fin.append_left]; exact baseUnits_mem_nonUnitsIn C hC i
        | right j => simp only [Fin.append_right]; exact freeParams_mem_nonUnitsIn C j
      | right j =>
        simp only [κ, Fin.append_right, Pi.zero_apply, map_zero, mul_zero]
        exact (hN' 0).1 (Submodule.zero_mem _)
    rw [h2] at h1
    have h4 := Submodule.sub_mem _ ((hN' _).2 h1) ((hN' _).2 h3)
    rw [add_sub_cancel_right] at h4
    exact (hN' _).1 h4
  refine ⟨fun i => ?_, fun l => ?_⟩
  · have h := key (Fin.castAdd C.d (Fin.castAdd C.c i))
    simpa [κ, Fin.append_left] using h
  · have h := key (Fin.castAdd C.d (Fin.natAdd C.r l))
    simpa [κ, Fin.append_left, Fin.append_right] using h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
