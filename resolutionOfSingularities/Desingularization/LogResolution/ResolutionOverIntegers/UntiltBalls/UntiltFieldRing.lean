import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

abbrev UntiltRing (_V : PerfectCompleteValuation p O) (ξ : WittVector p O) : Type u := WittVector p O ⧸ Ideal.span {ξ}

abbrev UntiltField (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : Type u := FractionRing (UntiltRing V ξ)

noncomputable def untiltRingNorm (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (x : UntiltRing V ξ) : ℝ≥0 :=
  untiltNorm V ξ (Function.surjInv Ideal.Quotient.mk_surjective x)

noncomputable def untiltFieldNorm (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (z : UntiltField V ξ) : ℝ≥0 :=
  untiltRingNorm V ξ (IsLocalization.sec (nonZeroDivisors (UntiltRing V ξ)) z).1 /
    untiltRingNorm V ξ ((IsLocalization.sec (nonZeroDivisors (UntiltRing V ξ)) z).2 : UntiltRing V ξ)

def UntiltFieldIsValued (V : PerfectCompleteValuation p O) : Prop :=
  ∀ ξ : WittVector p O, IsDistinguished V ξ →
    (∀ x : WittVector p O, untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = untiltNorm V ξ x) ∧
    IsDomain (UntiltRing V ξ) ∧
    (∀ z₁ z₂ : UntiltField V ξ, untiltFieldNorm V ξ (z₁ * z₂) = untiltFieldNorm V ξ z₁ * untiltFieldNorm V ξ z₂) ∧
    (∀ z₁ z₂ : UntiltField V ξ, untiltFieldNorm V ξ (z₁ + z₂) ≤ max (untiltFieldNorm V ξ z₁) (untiltFieldNorm V ξ z₂)) ∧
    (∀ z : UntiltField V ξ, untiltFieldNorm V ξ z = 0 ↔ z = 0) ∧
    (∀ x : UntiltRing V ξ, untiltFieldNorm V ξ (algebraMap _ _ x) = untiltRingNorm V ξ x) ∧
    (∀ z : UntiltField V ξ, untiltFieldNorm V ξ z ≤ 1 ↔ ∃ x : UntiltRing V ξ, algebraMap _ _ x = z)

def GaussQuotTeichmullerTorsionFree (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ϖ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 → ϖ ≠ 0 →
    V.v π₀ ≤ V.v ϖ →
    algebraMap (WittVector p O) _ (WittVector.teichmuller p ϖ) * f ∈ Ideal.span {distinguishedPowerSeries π₀ h} →
      f ∈ Ideal.span {distinguishedPowerSeries π₀ h}

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
