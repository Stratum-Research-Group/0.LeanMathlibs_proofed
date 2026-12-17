import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularFlatSpread
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.PBasisResidueLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalChartOfPreChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricPairFromLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem away_le_of_le_of_isUnitIn {A R : Subalgebra Λ K} (hAR : A ≤ R) {s : K} (hs : IsUnitIn R s) : away A s ≤ R := by
  unfold away
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hAR hx
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hs.2.2

theorem exists_away_le_away_inv_mem {A R : Subalgebra Λ K} (hR : R ∈ spec A) {s : K} (hsA : s ∈ A) (hsR : IsUnitIn R s) {b : K}
    (hb : b ∈ away A s) (hbR : IsUnitIn R b) :
    ∃ s' ∈ A, IsUnitIn R s' ∧ away A s ≤ away A s' ∧ b⁻¹ ∈ away A s' ∧ ∀ w ∈ away A s', ∃ N : ℕ, b ^ N * w ∈ away A s := by
  have hs0 : s ≠ 0 := hsR.2.1
  have hb0 : b ≠ 0 := hbR.2.1
  obtain ⟨n, hn⟩ := ((chartAxioms_of_isNoetherianRing Λ).mem_away hsA hs0).1 hb
  have hs'A : s * (s ^ n * b) ∈ A := A.mul_mem hsA hn
  have hs'0 : s * (s ^ n * b) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ hs0) hb0)
  have hsn : IsUnitIn R (s ^ n) := ⟨pow_mem hsR.1 n, pow_ne_zero _ hs0, by rw [← inv_pow]; exact pow_mem hsR.2.2 n⟩
  have hmemA : ∀ x ∈ A, x ∈ away A (s * (s ^ n * b)) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : (s * (s ^ n * b))⁻¹ ∈ away A (s * (s ^ n * b)) := Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨_, hs'A, isUnitIn_mul hsR (isUnitIn_mul hsn hbR), ?_, ?_, ?_⟩
  · unfold away
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hmemA x hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have e : s⁻¹ = (s ^ n * b) * (s * (s ^ n * b))⁻¹ := by field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (hmemA _ hn) hinv
  · have e : b⁻¹ = s ^ (n + 1) * (s * (s ^ n * b))⁻¹ := by field_simp; ring
    rw [e]
    exact Subalgebra.mul_mem _ (hmemA _ (pow_mem hsA _)) hinv
  · intro w hw
    obtain ⟨N, hN⟩ := ((chartAxioms_of_isNoetherianRing Λ).mem_away hs'A hs'0).1 hw
    refine ⟨N, ?_⟩
    have hk : s ^ ((n + 1) * N) * s⁻¹ ^ ((n + 1) * N) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hs0, one_pow]
    have e : (s * (s ^ n * b)) ^ N * w * (s⁻¹) ^ ((n + 1) * N) = b ^ N * w := by
      calc _ = (s ^ ((n + 1) * N) * s⁻¹ ^ ((n + 1) * N)) * (b ^ N * w) := by ring
        _ = _ := by rw [hk, one_mul]
    rw [← e]
    exact Subalgebra.mul_mem _ (show (s * (s ^ n * b)) ^ N * w ∈ away A s from Algebra.subset_adjoin (Or.inl hN))
      (pow_mem (show s⁻¹ ∈ away A s from Algebra.subset_adjoin (Or.inr rfl)) _)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_mem_nonUnitsIn_of_ne_zero {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {q : Fin C.r → ℤ} (hq : q ∈ C.Q)
    (hq0 : q ≠ 0) : unitMonomial C.e q ∈ nonUnitsIn R := by
  refine ⟨C.mem q hq, fun hU => hq0 ?_⟩
  exact C.inj q hq 0 C.Q.zero_mem _ hU (by simp [unitMonomial])

end

section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {C : Type*} [CommRing C] [CharP C p]

theorem toricPolynomialLift_toricMonomial (χ : Multiplicative Q →* C) {c : ℕ} (y : Fin c → C) (q : Q) :
    FlatRelativelyPerfectRecognition.toricPolynomialLift (p := p) χ y (toricMonomial (ZMod p) Q c q) = χ (Multiplicative.ofAdd q) := by
  simp [FlatRelativelyPerfectRecognition.toricPolynomialLift, toricMonomial, FlatRelativelyPerfectRecognition.monoidAlgebraLift, AddMonoidAlgebra.liftNCRingHom_single]

theorem toricPolynomialLift_X (χ : Multiplicative Q →* C) {c : ℕ} (y : Fin c → C) (i : Fin c) :
    FlatRelativelyPerfectRecognition.toricPolynomialLift (p := p) χ y (MvPolynomial.X i) = y i := by
  simp [FlatRelativelyPerfectRecognition.toricPolynomialLift]

end

end ToricPairFromLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
