import Desingularization.SemistableReduction.SncBlowups.EtaleCoordinateDerivations
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_mem_nonUnits_of_mem_sq {R : Subalgebra k K} (hN : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) = Desingularization.LogRegularModels.nonUnits R) (D : Derivation k K K)
    (hD : ∀ g ∈ R, D g ∈ R) {x : K}
    (hx : x ∈ ((Submodule.span R (Desingularization.LogRegularModels.nonUnits R) * Submodule.span R (Desingularization.LogRegularModels.nonUnits R) : Submodule R K) : Set K)) :
    D x ∈ Desingularization.LogRegularModels.nonUnits R := by
  have hN' : ∀ z, z ∈ Submodule.span R (Desingularization.LogRegularModels.nonUnits R) ↔ z ∈ Desingularization.LogRegularModels.nonUnits R := fun z => Set.ext_iff.1 hN z
  have hsm : ∀ f ∈ R, ∀ g ∈ Desingularization.LogRegularModels.nonUnits R, f * g ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro f hf g hg
    rw [← hN'] at hg ⊢
    have := Submodule.smul_mem _ (⟨f, hf⟩ : R) hg
    simpa [Subalgebra.smul_def] using this
  refine Submodule.mul_induction_on (C := fun x => D x ∈ Desingularization.LogRegularModels.nonUnits R) hx ?_ ?_
  · intro f hf g hg
    rw [hN'] at hf hg
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [← hN']
    refine Submodule.add_mem _ ((hN' _).2 ?_) ((hN' _).2 ?_)
    · rw [mul_comm]; exact hsm _ (hD g hg.1) _ hf
    · rw [mul_comm]; exact hsm _ (hD f hf.1) _ hg
  · intro a b ha hb
    rw [map_add, ← hN']
    exact Submodule.add_mem _ ((hN' _).2 ha) ((hN' _).2 hb)

theorem coeffs_mem_nonUnits_of_sum_mem_sq (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hLogChartTaylorExistsUnique : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartTaylorExistsUnique k) {R : Subalgebra k K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsPoint R) (hC : IsSncLogCoord C) (a : Fin C.r → K) (b : Fin C.c → K) (ha : ∀ i, a i ∈ R)
    (hb : ∀ l, b l ∈ R)
    (hx : ∑ i, a i * C.e i + ∑ l, b l * C.y l ∈
      ((Submodule.span R (Desingularization.LogRegularModels.nonUnits R) * Submodule.span R (Desingularization.LogRegularModels.nonUnits R) : Submodule R K) : Set K)) :
    (∀ i, a i ∈ Desingularization.LogRegularModels.nonUnits R) ∧ ∀ l, b l ∈ Desingularization.LogRegularModels.nonUnits R := by
  have hB := subalgebraSpectrumProperties k
  have hloc := (hB.pt hR).1
  have hN := hB.nonU_add hloc
  have hN' : ∀ z, z ∈ Submodule.span R (Desingularization.LogRegularModels.nonUnits R) ↔ z ∈ Desingularization.LogRegularModels.nonUnits R := fun z => Set.ext_iff.1 hN z
  obtain ⟨D, -, hDR, hDt, -⟩ := exists_derivations_isEtaleCoordinates hGC hLogChartTaylorExistsUnique C hR hC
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
  have hsum : ∑ i, a i * C.e i + ∑ l, b l * C.y l = ∑ m, κ m * coordinates C m := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp [κ, coordinates, Fin.append_left, Fin.append_right]
  have hsm : ∀ f ∈ R, ∀ g ∈ Desingularization.LogRegularModels.nonUnits R, f * g ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro f hf g hg
    rw [← hN'] at hg ⊢
    have := Submodule.smul_mem _ (⟨f, hf⟩ : R) hg
    simpa [Subalgebra.smul_def] using this
  have key : ∀ l, κ l ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro l
    have h1 := derivation_mem_nonUnits_of_mem_sq hN (D l) (hDR l) hx
    rw [hsum, map_sum] at h1
    have h2 : ∑ m, D l (κ m * coordinates C m) = κ l + ∑ m, coordinates C m * D l (κ m) := by
      simp only [Derivation.leibniz, smul_eq_mul, hDt, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      try ring
    have h3 : ∑ m, coordinates C m * D l (κ m) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [← hN']
      refine Submodule.sum_mem _ fun m _ => (hN' _).2 ?_
      induction m using Fin.addCases with
      | left j =>
        rw [mul_comm]
        refine hsm _ (hDR l _ (hκR _)) _ ?_
        simp only [coordinates, Fin.append_left]
        induction j using Fin.addCases with
        | left i => simp only [Fin.append_left]; exact e_mem_nonunits C hC i
        | right j => simp only [Fin.append_right]; exact y_mem_nonunits C j
      | right j =>
        simp only [κ, Fin.append_right, Pi.zero_apply, map_zero, mul_zero]
        exact (hN' 0).1 (Submodule.zero_mem _)
    rw [h2] at h1
    have := Submodule.sub_mem _ ((hN' _).2 h1) ((hN' _).2 h3)
    rw [add_sub_cancel_right] at this
    exact (hN' _).1 this
  refine ⟨fun i => ?_, fun l => ?_⟩
  · have := key (Fin.castAdd C.d (Fin.castAdd C.c i))
    simpa [κ, Fin.append_left] using this
  · have := key (Fin.castAdd C.d (Fin.natAdd C.r l))
    simpa [κ, Fin.append_left, Fin.append_right] using this

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
