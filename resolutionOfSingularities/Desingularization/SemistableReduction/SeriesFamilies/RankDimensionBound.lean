import Desingularization.SemistableReduction.SeriesFamilies.ReducedSeriesAlgebraicity
import Desingularization.SemistableReduction.SeriesFamilies.RatioIndependence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ResidueReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

variable {k : Type u} [Field k]

theorem le_dim_add_rank_of_ratiosAlgIndependentAt {K : Type u} [Field K] [Algebra k K] (hB : SubalgebraSpectrumProperties k) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    {z ξ : Subalgebra k K} [IsLocalRing z] (π : Desingularization.LogRegularModels.IdealSheaf k K) (hτ : PreservesCoeffs τ (z : Set K)) (hG : IsGenericTranslate τ z ξ) (hle : z ≤ ξ)
    (C' : Desingularization.LogRegularModels.LogCoordinates ξ (π ξ)) (c' : Desingularization.LogRegularModels.LogCoordinates z (π z)) (hr : c'.r = C'.r)
    (hS : ∀ m ∈ Desingularization.LogRegularModels.monomials π z, MapsToUnitMultiple (z : Set K) τ m) (hMQz : ∀ a ∈ c'.Q, LogCharts.laurentMonomial c'.e a ∈ Desingularization.LogRegularModels.monomials π z)
    (hMonomialUnitMulAt : ∀ m ∈ Desingularization.LogRegularModels.monomials π z, ∃ a ∈ c'.Q, Desingularization.LogRegularModels.IsUnitIn z (m / LogCharts.laurentMonomial c'.e a))
    {ρ : ℕ} (n u n' u' : Fin ρ → K) (hdat : ∀ i, n i ∈ Desingularization.LogRegularModels.monomials π z ∧ n' i ∈ Desingularization.LogRegularModels.monomials π z ∧ u i ∈ z ∧ u' i ∈ z)
    (hR : RatiosAlgIndependentAt z (fun i => C (n i)⁻¹ * τ (n i * u i)) (fun i => C (n' i)⁻¹ * τ (n' i * u' i))) :
    ρ ≤ C'.d + C'.r := by
  classical
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_extension_reductionRingHom hB τ hτ hG hle
  have hWm := apply_mem_of_isResidueBasis C'.res
  have hb := fun j : Fin c'.r => exists_sub_eq_of_closure_eq_top c'.gen (Pi.single j 1)
  let b : Fin c'.r → Fin c'.r → ℤ := fun j => (hb j).choose
  let b' : Fin c'.r → Fin c'.r → ℤ := fun j => (hb j).choose_spec.2.choose
  have hbQ : ∀ j, b j ∈ c'.Q := fun j => (hb j).choose_spec.1
  have hb'Q : ∀ j, b' j ∈ c'.Q := fun j => (hb j).choose_spec.2.choose_spec.1
  have hbd : ∀ j, b j - b' j = Pi.single j 1 := fun j => (hb j).choose_spec.2.choose_spec.2
  let s : Fin (C'.d + c'.r) → ResidueSeriesFractionField z σ :=
    Fin.append (fun j => Ψ ⟨C'.W j, hWm j⟩) (fun j => laurentMonomialCharacter τ c'.e (b j) / laurentMonomialCharacter τ c'.e (b' j))
  have hs : ∀ j : Fin C'.d, ∀ h : C'.W j ∈ ξ, ∃ i, s i = Ψ ⟨C'.W j, h⟩ :=
    fun j _ => ⟨Fin.castAdd _ j, by simp [s, Fin.append_left]⟩
  have ht : ∀ j : Fin c'.r, ∃ a ∈ c'.Q, ∃ a' ∈ c'.Q, a - a' = Pi.single j 1 ∧
      ∃ i, s i = laurentMonomialCharacter τ c'.e a / laurentMonomialCharacter τ c'.e a' :=
    fun j => ⟨b j, hbQ j, b' j, hb'Q j, hbd j, Fin.natAdd _ j, by simp [s, Fin.append_right]⟩
  have hΦ := isAlgebraicOverAdjoin_reductionRingHom τ hτ hle Ψ hΨ1 hΨ2 C'.res s hs
  have hind := algebraicIndependent_of_ratiosAlgIndependentAt hR
  have halg : ∀ i, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reduction z (C (n i)⁻¹ * τ (n i * u i))) /
        algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ)
          (reduction z (C (n' i)⁻¹ * τ (n' i * u' i)))) := by
    intro i
    obtain ⟨hn, hn', hu, hu'⟩ := hdat i
    rw [reduction_mul_eq_reducedNormalizedSeries_mul τ hτ hS hn hu, reduction_mul_eq_reducedNormalizedSeries_mul τ hτ hS hn' hu']
    exact isAlgebraicOverAdjoin_div (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_reducedNormalizedSeries τ hτ c'.e hS hMQz hMonomialUnitMulAt s hΦ c'.gen ht hn) (hΦ _))
      (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_reducedNormalizedSeries τ hτ c'.e hS hMQz hMonomialUnitMulAt s hΦ c'.gen ht hn') (hΦ _))
  have := card_le_of_algebraicIndependent_of_isAlgebraic _ s hind halg
  omega

end Desingularization.SemistableReduction.BallFamilies.ResidueReduction
