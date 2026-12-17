import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedReductionAlgebraicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ReductionsIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem le_numResidueLifts_add_card_of_terms {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    {z ξ : Subalgebra vk.integer K} [IsLocalRing z] (π : IdealSheaf vk K) (hτ : MapsCoeffsInto τ (z : Set K)) (hG : IsGenericTranslate τ z ξ) (hle : z ≤ ξ)
    (C' : LogCoordinates ξ (π ξ)) {r : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ)))
    (hgen : ∀ a : Fin r → ℤ, ∃ c : k, c ≠ 0 ∧ (c, a) ∈ Q)
    (hS : ∀ m ∈ monomials π z, ScalesByUnit (z : Set K) τ m) (hMQz : ∀ q ∈ Q, q.1 ≠ 0 → monomialTerm e q ∈ monomials π z)
    (hMonomialUnitMulTermZ : ∀ m ∈ monomials π z, ∃ q ∈ Q, q.1 ≠ 0 ∧ IsUnitIn z (m / monomialTerm e q))
    {ρ : ℕ} (n u n' u' : Fin ρ → K) (hdat : ∀ i, n i ∈ monomials π z ∧ n' i ∈ monomials π z ∧ u i ∈ z ∧ u' i ∈ z)
    (hR : ReductionsAlgebraicallyIndependent z (fun i => C (n i)⁻¹ * τ (n i * u i)) (fun i => C (n' i)⁻¹ * τ (n' i * u' i))) :
    ρ ≤ C'.d + r := by
  classical
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_ringHom_extend_reducedSeriesRingHom hB τ hτ hG hle
  have hWm := mem_of_isResidueTranscendenceBasis C'.res
  let s : Fin (C'.d + r) → ResidueSeriesFractionField z σ :=
    Fin.append (fun j => Ψ ⟨C'.W j, hWm j⟩) (fun j => monomialCharacter τ e (Pi.single j 1))
  have hs : ∀ j : Fin C'.d, ∀ h : C'.W j ∈ ξ, ∃ i, s i = Ψ ⟨C'.W j, h⟩ :=
    fun j _ => ⟨Fin.castAdd _ j, by simp [s, Fin.append_left]⟩
  have ht : ∀ j : Fin r, ∃ i, s i = monomialCharacter τ e (Pi.single j 1) :=
    fun j => ⟨Fin.natAdd _ j, by simp [s, Fin.append_right]⟩
  have hΦ := isAlgebraicOverAdjoin_reducedSeriesRingHom τ hτ hle Ψ hΨ1 hΨ2 C'.res s hs
  have hind := algebraicIndependent_of_reductionsAlgebraicallyIndependent hR
  have halg : ∀ i, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reduceModMaximal z (C (n i)⁻¹ * τ (n i * u i))) /
        algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ)
          (reduceModMaximal z (C (n' i)⁻¹ * τ (n' i * u' i)))) := by
    intro i
    obtain ⟨hn, hn', hu, hu'⟩ := hdat i
    rw [reduceModMaximal_monomial_mul_eq τ hτ hS hn hu, reduceModMaximal_monomial_mul_eq τ hτ hS hn' hu']
    exact isAlgebraicOverAdjoin_div (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_normalizedReduction τ hτ e hS hMQz hMonomialUnitMulTermZ s hΦ hgen ht hn) (hΦ _))
      (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_normalizedReduction τ hτ e hS hMQz hMonomialUnitMulTermZ s hΦ hgen ht hn') (hΦ _))
  exact le_of_algebraicIndependent_of_isAlgebraic_adjoin _ s hind halg

theorem le_numResidueLifts_add_monomialRank {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    {z ξ : Subalgebra vk.integer K} [IsLocalRing z] (π : IdealSheaf vk K) (hτ : MapsCoeffsInto τ (z : Set K)) (hG : IsGenericTranslate τ z ξ) (hle : z ≤ ξ)
    (C' : LogCoordinates ξ (π ξ)) (c' : LogCoordinates z (π z)) (hr : c'.r = C'.r)
    (hS : ∀ m ∈ monomials π z, ScalesByUnit (z : Set K) τ m) (hMQz : ∀ q ∈ c'.monoid, q.1 ≠ 0 → monomialTerm c'.e q ∈ monomials π z)
    (hMonomialUnitMulTermZ : ∀ m ∈ monomials π z, ∃ q ∈ c'.monoid, q.1 ≠ 0 ∧ IsUnitIn z (m / monomialTerm c'.e q))
    {ρ : ℕ} (n u n' u' : Fin ρ → K) (hdat : ∀ i, n i ∈ monomials π z ∧ n' i ∈ monomials π z ∧ u i ∈ z ∧ u' i ∈ z)
    (hR : ReductionsAlgebraicallyIndependent z (fun i => C (n i)⁻¹ * τ (n i * u i)) (fun i => C (n' i)⁻¹ * τ (n' i * u' i))) :
    ρ ≤ C'.d + C'.r := by
  have h := le_numResidueLifts_add_card_of_terms hB τ π hτ hG hle C' c'.e c'.monoid (fun a => LogSubmersiveTaylorSubstitution.exists_ne_zero_mem_polytopeMonoid c'.t a) hS hMQz hMonomialUnitMulTermZ
    n u n' u' hdat hR
  omega

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
