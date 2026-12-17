import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisAlgebraicity
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RatiosIndependence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

variable {k : Type u} [Field k]

theorem le_card_add_numMonomials_of_ratiosAlgIndependent {K : Type u} [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    {z ξ : Subalgebra k K} [IsLocalRing z] (π : IdealSheaf k K) (hτ : Preserves τ (z : Set K)) (hG : IsGenericTranslate τ z ξ) (hle : z ≤ ξ)
    (C' : LogCoordinates ξ (π ξ)) (c' : LogCoordinates z (π z)) (hr : c'.r = C'.r)
    (hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m) (hMQz : ∀ a ∈ c'.Q, LogCharts.laurentMonomial c'.e a ∈ monomials π z)
    (hMonomialUnitFactor : ∀ m ∈ monomials π z, ∃ a ∈ c'.Q, IsUnitIn z (m / LogCharts.laurentMonomial c'.e a))
    {ρ : ℕ} (n u n' u' : Fin ρ → K) (hdat : ∀ i, n i ∈ monomials π z ∧ n' i ∈ monomials π z ∧ u i ∈ z ∧ u' i ∈ z)
    (hR : RatiosAlgIndependent z (fun i => C (n i)⁻¹ * τ (n i * u i)) (fun i => C (n' i)⁻¹ * τ (n' i * u' i)))
    (hk : FixesBaseModMaximal τ hτ) {d' : ℕ} (W' : Fin d' → K) (hW' : LiftsResidueTranscendenceBasis ξ W') :
    ρ ≤ d' + C'.r := by
  classical
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_ringHom_extend_residueSeriesRingHom hB τ hτ hG hle
  have hWm : ∀ j, W' j ∈ ξ := fun j => by
    have := (hW'.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)).1
    simpa using this
  have hb := fun j : Fin c'.r => exists_sub_eq_of_closure_eq_top c'.gen (Pi.single j 1)
  let b : Fin c'.r → Fin c'.r → ℤ := fun j => (hb j).choose
  let b' : Fin c'.r → Fin c'.r → ℤ := fun j => (hb j).choose_spec.2.choose
  have hbQ : ∀ j, b j ∈ c'.Q := fun j => (hb j).choose_spec.1
  have hb'Q : ∀ j, b' j ∈ c'.Q := fun j => (hb j).choose_spec.2.choose_spec.1
  have hbd : ∀ j, b j - b' j = Pi.single j 1 := fun j => (hb j).choose_spec.2.choose_spec.2
  let s : Fin (d' + c'.r) → ResidueSeriesFractionField z σ :=
    Fin.append (fun j => Ψ ⟨W' j, hWm j⟩) (fun j => monomialCharacter τ c'.e (b j) / monomialCharacter τ c'.e (b' j))
  have hs : ∀ j : Fin d', ∀ h : W' j ∈ ξ, ∃ i, s i = Ψ ⟨W' j, h⟩ :=
    fun j _ => ⟨Fin.castAdd _ j, by simp [s, Fin.append_left]⟩
  have ht : ∀ j : Fin c'.r, ∃ a ∈ c'.Q, ∃ a' ∈ c'.Q, a - a' = Pi.single j 1 ∧
      ∃ i, s i = monomialCharacter τ c'.e a / monomialCharacter τ c'.e a' :=
    fun j => ⟨b j, hbQ j, b' j, hb'Q j, hbd j, Fin.natAdd _ j, by simp [s, Fin.append_right]⟩
  have hΦ := isAlgebraicOverAdjoin_residueSeriesRingHom τ hτ hle Ψ hΨ1 hΨ2 hk hW' s hs
  have hind := algebraicIndependent_of_ratiosAlgIndependent hR
  have halg : ∀ i, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeries z (C (n i)⁻¹ * τ (n i * u i))) /
        algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ)
          (residueSeries z (C (n' i)⁻¹ * τ (n' i * u' i)))) := by
    intro i
    obtain ⟨hn, hn', hu, hu'⟩ := hdat i
    rw [residueSeries_mul_eq_normalizedResidueSeries_mul τ hτ hS hn hu, residueSeries_mul_eq_normalizedResidueSeries_mul τ hτ hS hn' hu']
    exact isAlgebraicOverAdjoin_div (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_normalizedResidueSeries τ hτ c'.e hS hMQz hMonomialUnitFactor s hΦ c'.gen ht hn) (hΦ _))
      (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_normalizedResidueSeries τ hτ c'.e hS hMQz hMonomialUnitFactor s hΦ c'.gen ht hn') (hΦ _))
  have := le_of_algebraicIndependent_of_isAlgebraic_adjoin _ s hind halg
  omega

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
