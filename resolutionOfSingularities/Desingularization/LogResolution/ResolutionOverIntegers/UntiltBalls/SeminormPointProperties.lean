import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsMulUltrametricSeminorm {R : Type*} [CommRing R] (w : R → ℝ≥0) : Prop :=
  w 0 = 0 ∧ w 1 = 1 ∧ (∀ x y, w (x * y) = w x * w y) ∧ ∀ x y, w (x + y) ≤ max (w x) (w y)

def SeminormEqEvalZMod (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (N : ℕ) (w : MvPolynomial (Fin N) (ZMod p) → ℝ≥0), IsMulUltrametricSeminorm w → (∀ f, w f ≤ 1) →
    ∃ τ : Fin N → O, ∀ f, w f = V.v (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O) τ f)

def ExistsPointOfSeminorm (V : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots V → SeminormEqEvalZMod V →
  ∀ (R : Type u) [CommRing R] [Algebra.FiniteType ℤ R] (w : R → ℝ≥0), IsMulUltrametricSeminorm w → (∀ x, w x ≤ 1) →
    w (p : R) < 1 →
    ∃ (ξ : WittVector p O) (η : R →+* UntiltRing V ξ), IsDistinguished V ξ ∧ ∀ r, untiltRingNorm V ξ (η r) = w r

def ResClasses (V : PerfectCompleteValuation p O) : Type u := {s : Set O // ∃ x, s = {y | V.v (y - x) < 1}}

def GaussNormLaurentIsLUB (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (l : ℕ)
    (F : (Fin l →₀ ℤ) →₀ MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ < 1 →
    IsLUB ((fun q : (Fin n → O) ×
          (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) × (Fin l → Oˣ) =>
        untiltNorm V (q.2.1 (distinguishedPowerSeries π₀ h))
          (F.sum fun J g => q.2.1 g * ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i) :
            (WittVector p O)ˣ) : WittVector p O))) ''
        {q | IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 ≤ V.v ρ})
      (F.support.sup fun J => gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (F J)))

def ExistsGenericPoint (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (ι : Type u)
    (fs : ι → MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ < 1 → Cardinal.mk ι < Cardinal.mk (ResClasses V) →
    ∃ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ ∧ ballRadius V ε ≤ V.v ρ ∧
      ∀ i, untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (fs i)) = gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (fs i))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
