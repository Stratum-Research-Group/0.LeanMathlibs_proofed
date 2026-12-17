import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialCharacter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslationScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

lemma mem_of_isResidueTranscendenceBasis {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {ξ : Subalgebra vk.integer K} {d : ℕ} {W : Fin d → K}
    (hW : IsResidueTranscendenceBasis ξ W) (j : Fin d) : W j ∈ ξ := by
  have := (hW.1 (MvPolynomial.X j) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X j)).1
  simpa using this

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {z : Subalgebra vk.integer K} [IsLocalRing z] {σ : Type}
variable (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : MapsCoeffsInto τ (z : Set K))

lemma normalizedReduction_algebraMap_mul {c : k} (hc : c ≠ 0) (m : K) : normalizedReduction (z := z) τ (algebraMap k K c * m) = normalizedReduction τ m := by
  unfold normalizedReduction
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
  have : C (algebraMap k K c * m)⁻¹ * τ (algebraMap k K c * m) = C m⁻¹ * τ m := by
    rw [map_mul τ, τ.commutes, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hc', one_mul]
  rw [this]

theorem isAlgebraicOverAdjoin_normalizedReduction {π : IdealSheaf vk K} {r : ℕ} (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))}
    (hS : ∀ m ∈ monomials π z, ScalesByUnit (z : Set K) τ m)
    (hMonomialTermMem : ∀ q ∈ Q, q.1 ≠ 0 → monomialTerm e q ∈ monomials π z)
    (hMonomialUnitMulTerm : ∀ m ∈ monomials π z, ∃ q ∈ Q, q.1 ≠ 0 ∧ IsUnitIn z (m / monomialTerm e q))
    {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ)
    (hΦ : ∀ f : z, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reducedSeriesRingHom τ hτ f)))
    (hgen : ∀ a : Fin r → ℤ, ∃ c : k, c ≠ 0 ∧ (c, a) ∈ Q)
    (ht : ∀ j : Fin r, ∃ i, s i = monomialCharacter τ e (Pi.single j 1))
    {m : K} (hm : m ∈ monomials π z) : IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (normalizedReduction τ m) := by
  have hSc : ∀ a ∈ (⊤ : AddSubmonoid (Fin r → ℤ)), ScalesByUnit (z : Set K) τ (LogCharts.laurentMonomial e a) := by
    intro a _
    obtain ⟨c, hc, hq⟩ := hgen a
    have h1 := ScalesByUnit.scalesByUnit_mul (ScalesByUnit.scalesByUnit_algebraMap τ z c⁻¹) (hS _ (hMonomialTermMem _ hq hc))
    have h2 : algebraMap k K c⁻¹ * monomialTerm e (c, a) = LogCharts.laurentMonomial e a := by
      show algebraMap k K c⁻¹ * (algebraMap k K c * LogCharts.laurentMonomial e a) = LogCharts.laurentMonomial e a
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rwa [h2] at h1
  obtain ⟨q, hq, hq0, hv⟩ := hMonomialUnitMulTerm m hm
  have hne : monomialTerm e q ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0
  have hme : m = m / monomialTerm e q * monomialTerm e q := (div_mul_cancel₀ m hne).symm
  rw [hme, normalizedReduction_mul τ (hasCoeffsIn_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1))
    (hasCoeffsIn_and_hasUnitCoeff_of_scalesByUnit τ (hS _ (hMonomialTermMem q hq hq0)) hne).1, normalizedReduction_of_isUnitIn τ hτ hv]
  refine isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_algebraMap s _) (hΦ _)) ?_
  rw [show monomialTerm e q = algebraMap k K q.1 * LogCharts.laurentMonomial e q.2 from rfl, normalizedReduction_algebraMap_mul τ hq0]
  exact isAlgebraicOverAdjoin_monomialCharacter hSc s (by simp)
    (fun j => by
      obtain ⟨i, hi⟩ := ht j
      exact ⟨Pi.single j 1, trivial, 0, trivial, sub_zero _, i, by rw [monomialCharacter_zero, div_one]; exact hi⟩)
    (AddSubmonoid.mem_top _)

lemma reduceModMaximal_monomial_mul_eq {π : IdealSheaf vk K} (hS : ∀ m ∈ monomials π z, ScalesByUnit (z : Set K) τ m) {n u : K} (hn : n ∈ monomials π z)
    (hu : u ∈ z) :
    algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reduceModMaximal z (C n⁻¹ * τ (n * u))) =
      normalizedReduction τ n * algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reducedSeriesRingHom τ hτ ⟨u, hu⟩) := by
  unfold normalizedReduction
  rw [← map_mul, reducedSeriesRingHom_apply, ← reduceModMaximal_mul (hasCoeffsIn_and_hasUnitCoeff_of_scalesByUnit τ (hS n hn) hn.2.1).1 (hτ u hu), map_mul, mul_assoc]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
