import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomialCharacter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ResidueReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

lemma exists_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ b ∈ Q, ∃ b' ∈ Q, b - b' = a := by
  have hmem : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hgen ▸ AddSubgroup.mem_top a
  induction hmem using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, sub_zero x⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, sub_zero 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, b1', hb1', rfl⟩ := hx
    obtain ⟨b2, hb2, b2', hb2', rfl⟩ := hy
    exact ⟨b1 + b2, Q.add_mem hb1 hb2, b1' + b2', Q.add_mem hb1' hb2', by abel⟩
  | neg x _ hx =>
    obtain ⟨b, hb, b', hb', rfl⟩ := hx
    exact ⟨b', hb', b, hb, by abel⟩

lemma apply_mem_of_isResidueBasis {k K : Type u} [Field k] [Field K] [Algebra k K] {ξ : Subalgebra k K} {d : ℕ} {W : Fin d → K}
    (hW : Desingularization.LogRegularModels.IsResidueTranscendenceBasis ξ W) (j : Fin d) : W j ∈ ξ := by
  have h := (hW.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)).1
  simpa using h

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}
variable (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : PreservesCoeffs τ (z : Set K))

theorem isAlgebraicOverAdjoin_reducedNormalizedSeries {π : Desingularization.LogRegularModels.IdealSheaf k K} {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)}
    (hS : ∀ m ∈ Desingularization.LogRegularModels.monomials π z, MapsToUnitMultiple (z : Set K) τ m)
    (hLaurentMemMonomials : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ Desingularization.LogRegularModels.monomials π z) (hMonomialUnitTimesLaurent : ∀ m ∈ Desingularization.LogRegularModels.monomials π z, ∃ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn z (m / LogCharts.laurentMonomial e a))
    {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ)
    (hΦ : ∀ f : z, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reductionRingHom τ hτ f)))
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (ht : ∀ j : Fin r, ∃ b ∈ Q, ∃ b' ∈ Q, b - b' = Pi.single j 1 ∧ ∃ i, s i = laurentMonomialCharacter τ e b / laurentMonomialCharacter τ e b')
    {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π z) : IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (reducedNormalizedSeries τ m) := by
  obtain ⟨a, ha, hv⟩ := hMonomialUnitTimesLaurent m hm
  have hme : m = m / LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e a := (div_mul_cancel₀ m (laurentMonomial_ne_zero e a)).symm
  rw [hme, reducedNormalizedSeries_mul τ (hasCoeffsIn_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1))
    (hasCoeffsIn_and_hasUnitCoeff_of_mapsToUnitMultiple τ (hS _ (hLaurentMemMonomials a ha)) (laurentMonomial_ne_zero e a)).1, reducedNormalizedSeries_of_isUnit τ hτ hv]
  refine isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_algebraMap s _) (hΦ _)) ?_
  exact isAlgebraicOverAdjoin_laurentMonomialCharacter (fun a ha => hS _ (hLaurentMemMonomials a ha)) s hgen ht ha

lemma reduction_mul_eq_reducedNormalizedSeries_mul {π : Desingularization.LogRegularModels.IdealSheaf k K} (hS : ∀ m ∈ Desingularization.LogRegularModels.monomials π z, MapsToUnitMultiple (z : Set K) τ m) {n u : K} (hn : n ∈ Desingularization.LogRegularModels.monomials π z)
    (hu : u ∈ z) :
    algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reduction z (C n⁻¹ * τ (n * u))) =
      reducedNormalizedSeries τ n * algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reductionRingHom τ hτ ⟨u, hu⟩) := by
  unfold reducedNormalizedSeries
  rw [← map_mul, reductionRingHom_apply, ← reduction_mul (hasCoeffsIn_and_hasUnitCoeff_of_mapsToUnitMultiple τ (hS n hn) hn.2.1).1 (hτ u hu), map_mul, mul_assoc]

end
end Desingularization.SemistableReduction.BallFamilies.ResidueReduction
