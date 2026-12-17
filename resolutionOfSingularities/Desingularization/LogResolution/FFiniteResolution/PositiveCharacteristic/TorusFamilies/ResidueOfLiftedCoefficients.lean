import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K)

theorem hasCoeffsIn_inrDegreeZeroPart {σ β : Type} {F : MvPowerSeries (σ ⊕ β) K} (hF : HasCoeffsIn (z : Set K) F) :
    HasCoeffsIn (z : Set K) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F) := by
  intro d
  rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart]
  split_ifs
  · exact hF d
  · exact z.zero_mem

variable [IsLocalRing z]

theorem map_residue_liftCoeffs_sum_monomialProduct {τ : Type} {n D : ℕ} (F G : Fin n → MvPowerSeries τ K) (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → K) (hg : ∀ ν, g ν ∈ z)
    (hS : HasCoeffsIn (z : Set K) (∑ ν ∈ s, C (g ν) * monomialProduct D F G ν)) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ hS) =
      ∑ ν ∈ s, C (IsLocalRing.residue z ⟨g ν, hg ν⟩) * monomialProduct D (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (F i) (hF i)))
        (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z (G i) (hG i))) ν := by
  rw [liftCoeffs_eq_of_map_eq z _ hS (∑ ν ∈ s, C (⟨g ν, hg ν⟩ : z) * ∏ i, liftCoeffs z (F i) (hF i) ^ ν i * liftCoeffs z (G i) (hG i) ^ (D - ν i))]
  · simp only [map_sum, map_mul, map_prod, map_pow, MvPowerSeries.map_C]
    rfl
  · simp only [map_sum, map_mul, map_prod, map_pow, MvPowerSeries.map_C, map_liftCoeffs]
    rfl

theorem map_residue_liftCoeffs_renameVars {σ β : Type} (F : MvPowerSeries σ K) (h1 : HasCoeffsIn (z : Set K) (renameVars (Sum.inl : σ → σ ⊕ β) F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ h1) =
      renameVars Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)) := by
  ext d
  rw [coeff_map, coeff_liftCoeffs]
  by_cases h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d
  · obtain ⟨d₀, rfl⟩ := h
    rw [coeff_renameVars_mapDomain sum_inl_injective (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)), coeff_map, coeff_liftCoeffs]
    congr 1
    exact Subtype.ext (coeff_renameVars_mapDomain sum_inl_injective F d₀)
  · have e : (⟨coeff d (renameVars Sum.inl F), h1 d⟩ : z) = 0 := Subtype.ext (coeff_renameVars_eq_zero_of_not_exists F h)
    rw [e, map_zero, coeff_renameVars_eq_zero_of_not_exists _ h]

theorem map_residue_liftCoeffs_inrDegreeZeroPart {σ β : Type} (F : MvPowerSeries (σ ⊕ β) K) (h1 : HasCoeffsIn (z : Set K) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z _ h1) = inrDegreeZeroPart (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F h2)) := by
  classical
  ext d
  rw [coeff_map, coeff_liftCoeffs, coeff_inrDegreeZeroPart]
  split_ifs with h
  · rw [coeff_map, coeff_liftCoeffs]
    congr 1
    apply Subtype.ext
    show coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F) = coeff d F
    rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart, if_pos h]
  · have e : (⟨coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F), h1 d⟩ : z) = 0 := Subtype.ext (by
      show coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F) = 0
      rw [inrDegreeZeroPart_eq_of_field, coeff_inrDegreeZeroPart, if_neg h])
    rw [e, map_zero]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
