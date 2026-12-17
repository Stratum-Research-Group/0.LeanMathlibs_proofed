import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialCharacter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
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

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}
variable (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K))

theorem isAlgebraicOverAdjoin_normalizedResidueSeries {π : IdealSheaf k K} {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)}
    (hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m)
    (hLaurentMonomialMem : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ monomials π z) (hMonomialsUnitMulLaurent : ∀ m ∈ monomials π z, ∃ a ∈ Q, IsUnitIn z (m / LogCharts.laurentMonomial e a))
    {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ)
    (hΦ : ∀ f : z, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f)))
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (ht : ∀ j : Fin r, ∃ b ∈ Q, ∃ b' ∈ Q, b - b' = Pi.single j 1 ∧ ∃ i, s i = monomialCharacter τ e b / monomialCharacter τ e b')
    {m : K} (hm : m ∈ monomials π z) : IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (normalizedResidueSeries τ m) := by
  obtain ⟨a, ha, hv⟩ := hMonomialsUnitMulLaurent m hm
  have hme : m = m / LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e a := (div_mul_cancel₀ m (laurentMonomial_ne_zero e a)).symm
  rw [hme, normalizedResidueSeries_mul τ (hasCoeffsIn_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1))
    (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ (hS _ (hLaurentMonomialMem a ha)) (laurentMonomial_ne_zero e a)).1, normalizedResidueSeries_of_isUnitIn τ hτ hv]
  refine isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_algebraMap s _) (hΦ _)) ?_
  exact isAlgebraicOverAdjoin_monomialCharacter (fun a ha => hS _ (hLaurentMonomialMem a ha)) s hgen ht ha

lemma residueSeries_mul_eq_normalizedResidueSeries_mul {π : IdealSheaf k K} (hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m) {n u : K} (hn : n ∈ monomials π z)
    (hu : u ∈ z) :
    algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeries z (C n⁻¹ * τ (n * u))) =
      normalizedResidueSeries τ n * algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ ⟨u, hu⟩) := by
  unfold normalizedResidueSeries
  rw [← map_mul, residueSeriesRingHom_apply, ← residueSeries_mul (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ (hS n hn) hn.2.1).1 (hτ u hu), map_mul, mul_assoc]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
