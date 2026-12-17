import LargeCharacteristic.Mixed.LogDescent.Defs

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

def LogOLiftProp {d : ℕ} (gau : Gauge (d + 2)) (p₀ : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < logOMu O e → logOWeights gau O e ≠ 0 →
      ∃ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ),
        IsLogLift (logOIdeal gau O e) (logOCentre gau O e) e (logOWeights gau O e) x Y u w ∧
          IsIndependentModulo e x Y u

def LogOMapRingEquivProp {d : ℕ} (gau : Gauge (d + 2)) (p₀ : ℕ) : Prop :=
  ∀ (O O' : Type u) [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']
    {ι : Type} [Fintype ι] (e : ι → O) (φ : O ≃+* O'), LogLocal p₀ d O e →
      logOMu O' (fun j => φ (e j)) = logOMu O e ∧ logOVal gau O' (fun j => φ (e j)) = logOVal gau O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau O' (fun j => φ (e j)) r = (logOIdeal gau O e r).map φ) ∧
        logOCentre gau O' (fun j => φ (e j)) = (logOCentre gau O e).map φ ∧
        logOWeights gau O' (fun j => φ (e j)) = logOWeights gau O e

def LogOReindexProp {d : ℕ} (gau : Gauge (d + 2)) (p₀ : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι ι' : Type} [Fintype ι] [Fintype ι']
    (e : ι → O) (σ : ι' ≃ ι), LogLocal p₀ d O e →
      logOMu O (e ∘ σ) = logOMu O e ∧ logOVal gau O (e ∘ σ) = logOVal gau O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau O (e ∘ σ) r = logOIdeal gau O e r) ∧
        logOCentre gau O (e ∘ σ) = logOCentre gau O e ∧ logOWeights gau O (e ∘ σ) = logOWeights gau O e ∘ σ

def LogOIneqProp {d : ℕ} (gau : Gauge (d + 2)) (p₀ : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) →
      LogLocal p₀ d (Localization.AtPrime y) (logSub e y) ∧
        logIoValue (logOMu O e) (logOVal gau O e) ≤
          logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
            (logOVal gau (Localization.AtPrime y) (logSub e y))

end LargeCharacteristic.Mixed

end
