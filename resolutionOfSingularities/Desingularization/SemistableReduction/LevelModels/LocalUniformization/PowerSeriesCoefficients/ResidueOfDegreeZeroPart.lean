import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LiftToSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra vk.integer K)

theorem hasCoeffsIn_degreeZeroPartInr {σ β : Type} {F : MvPowerSeries (σ ⊕ β) K} (hF : HasCoeffsIn (z : Set K) F) :
    HasCoeffsIn (z : Set K) (degreeZeroPartInr F) := by
  intro d
  rw [degreeZeroPartInr_eq_degreeZeroInRight, coeff_degreeZeroInRight]
  split_ifs
  · exact hF d
  · exact z.zero_mem

variable [IsLocalRing z]

theorem map_residue_liftToSubalgebra_sum_pairMonomial {τ : Type} {n D : ℕ} (F G : Fin n → MvPowerSeries τ K) (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → K) (hg : ∀ ν, g ν ∈ z)
    (hS : HasCoeffsIn (z : Set K) (∑ ν ∈ s, C (g ν) * pairMonomial D F G ν)) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z _ hS) =
      ∑ ν ∈ s, C (IsLocalRing.residue z ⟨g ν, hg ν⟩) * pairMonomial D (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z (F i) (hF i)))
        (fun i => MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z (G i) (hG i))) ν := by
  rw [liftToSubalgebra_unique z _ hS (∑ ν ∈ s, C (⟨g ν, hg ν⟩ : z) * ∏ i, liftToSubalgebra z (F i) (hF i) ^ ν i * liftToSubalgebra z (G i) (hG i) ^ (D - ν i))]
  · simp only [RingHom.map_finsetSum, map_mul, map_prod, map_pow, MvPowerSeries.map_C]
    rfl
  · simp only [RingHom.map_finsetSum, map_mul, map_prod, map_pow, MvPowerSeries.map_C, map_liftToSubalgebra]
    rfl

theorem map_residue_liftToSubalgebra_rename_inl {σ β : Type} (F : MvPowerSeries σ K) (h1 : HasCoeffsIn (z : Set K) (rename (Sum.inl : σ → σ ⊕ β) F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z _ h1) =
      rename Sum.inl (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F h2)) := by
  ext d
  rw [coeff_map, coeff_liftToSubalgebra]
  by_cases h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d
  · obtain ⟨d₀, rfl⟩ := h
    rw [coeff_rename_mapDomain sum_inl_injective (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F h2)), coeff_map, coeff_liftToSubalgebra]
    congr 1
    exact Subtype.ext (coeff_rename_mapDomain sum_inl_injective F d₀)
  · have e : (⟨coeff d (rename Sum.inl F), h1 d⟩ : z) = 0 := Subtype.ext (coeff_rename_eq_zero_of_not_exists F h)
    rw [e, map_zero, coeff_rename_eq_zero_of_not_exists _ h]

theorem map_residue_liftToSubalgebra_degreeZeroPartInr {σ β : Type} (F : MvPowerSeries (σ ⊕ β) K) (h1 : HasCoeffsIn (z : Set K) (degreeZeroPartInr F))
    (h2 : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z _ h1) = degreeZeroInRight (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F h2)) := by
  classical
  ext d
  rw [coeff_map, coeff_liftToSubalgebra, coeff_degreeZeroInRight]
  split_ifs with h
  · rw [coeff_map, coeff_liftToSubalgebra]
    congr 1
    apply Subtype.ext
    show coeff d (degreeZeroPartInr F) = coeff d F
    rw [degreeZeroPartInr_eq_degreeZeroInRight, coeff_degreeZeroInRight, if_pos h]
  · have e : (⟨coeff d (degreeZeroPartInr F), h1 d⟩ : z) = 0 := Subtype.ext (by
      show coeff d (degreeZeroPartInr F) = 0
      rw [degreeZeroPartInr_eq_degreeZeroInRight, coeff_degreeZeroInRight, if_neg h])
    rw [e, map_zero]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
