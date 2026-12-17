import Desingularization.SemistableReduction.SeriesFamilies.LiftCoeffsResidue
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.AddedVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.PolynomialsOnBoxes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K)

theorem hasCoeffsIn_constantPartInAddedVars {σ β : Type} {F : MvPowerSeries (σ ⊕ β) K} (hF : HasCoeffsIn (z : Set K) F) :
    HasCoeffsIn (z : Set K) (constantPartInAddedVars F) := by
  intro d
  rw [constantPartInAddedVars_eq_inrDegreeZeroPart, coeff_inrDegreeZeroPart]
  split_ifs
  · exact hF d
  · exact z.zero_mem

variable [IsLocalRing z]

theorem map_residue_liftCoeffs_sum_pairMonomial {τ : Type} {n D : ℕ} (F G : Fin n → MvPowerSeries τ K) (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → K) (hg : ∀ ν, g ν ∈ z)
    (hS : HasCoeffsIn (z : Set K) (∑ ν ∈ s, C (g ν) * pairMonomial D F G ν)) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ hS) =
      ∑ ν ∈ s, C (IsLocalRing.residue z ⟨g ν, hg ν⟩) * pairMonomial D (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (F i) (hF i)))
        (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (G i) (hG i))) ν := by
  rw [liftCoeffs_eq_of_map_eq z _ hS (∑ ν ∈ s, C (⟨g ν, hg ν⟩ : z) * ∏ i, liftCoeffs z (F i) (hF i) ^ ν i * liftCoeffs z (G i) (hG i) ^ (D - ν i))]
  · simp only [map_sum, map_mul, map_prod, map_pow, MvPowerSeries.map_C]
    rfl
  · simp only [map_sum, map_mul, map_prod, map_pow, MvPowerSeries.map_C, map_liftCoeffs]
    rfl

theorem map_residue_liftCoeffs_rename_inl {σ β : Type} (F : MvPowerSeries σ K) (h1 : HasCoeffsIn (z : Set K) (rename (Sum.inl : σ → σ ⊕ β) F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ h1) =
      rename Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)) := by
  ext d
  rw [coeff_map, coeff_liftCoeffs]
  by_cases h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d
  · obtain ⟨d₀, rfl⟩ := h
    rw [coeff_rename_mapDomain sum_inl_injective (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)), coeff_map, coeff_liftCoeffs]
    congr 1
    exact Subtype.ext (coeff_rename_mapDomain sum_inl_injective F d₀)
  · have e : (⟨coeff d (rename Sum.inl F), h1 d⟩ : z) = 0 := Subtype.ext (coeff_rename_of_not_exists_mapDomain_eq F h)
    rw [e, map_zero, coeff_rename_of_not_exists_mapDomain_eq _ h]

theorem map_residue_liftCoeffs_constantPartInAddedVars {σ β : Type} (F : MvPowerSeries (σ ⊕ β) K) (h1 : HasCoeffsIn (z : Set K) (constantPartInAddedVars F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ h1) = inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)) := by
  classical
  ext d
  rw [coeff_map, coeff_liftCoeffs, coeff_inrDegreeZeroPart]
  split_ifs with h
  · rw [coeff_map, coeff_liftCoeffs]
    congr 1
    apply Subtype.ext
    show coeff d (constantPartInAddedVars F) = coeff d F
    rw [constantPartInAddedVars_eq_inrDegreeZeroPart, coeff_inrDegreeZeroPart, if_pos h]
  · have e : (⟨coeff d (constantPartInAddedVars F), h1 d⟩ : z) = 0 := Subtype.ext (by
      show coeff d (constantPartInAddedVars F) = 0
      rw [constantPartInAddedVars_eq_inrDegreeZeroPart, coeff_inrDegreeZeroPart, if_neg h])
    rw [e, map_zero]

end
end Desingularization.SemistableReduction.BallFamilies.AddedVariables
