import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.GenericLogMu
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv2

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

theorem logGen_eps_ne_zero (hlift : LogOLiftProp.{u} gau p₀) (hineq : LogOIneqProp.{u} gau p₀)
    (hreindex : LogOReindexProp.{u} gau p₀) (hmap : LogOMapRingEquivProp.{u} gau p₀) : ∀ (B : Type u) [CommRing B], IsExcellentRing B → ∀ {ι : Type} [Fintype ι]
    (e : ι → B) (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
        logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          logIoValue (logOMu (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) =
            logIoValue (logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
              (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) := by
  intro B _ hB ι _ e q _ he hq hμε
  obtain ⟨g₁, hg₁q, h₁⟩ := logGen_mu_eq_inv1_le gau hg hlift B hB e q he hq hμε
  obtain ⟨g₂, hg₂q, h₂⟩ := logGen_inv1_ge gau hg hlift B hB e q he hq hμε
  refine ⟨g₁ * g₂, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hg₁q hg₂q, ?_⟩
  intro z _ hqz hgz hz
  have hg₁z : g₁ ∉ z := fun h => hgz (Ideal.mul_mem_right _ _ h)
  have hg₂z : g₂ ∉ z := fun h => hgz (Ideal.mul_mem_left _ _ h)
  obtain ⟨hμ, hle⟩ := h₁ z hqz hg₁z hz
  have hge := h₂ z hqz hg₂z hz
  have h1 := le_antisymm hle hge
  have h2 := logGen_inv2_eq gau hg hineq hreindex hmap B hB e q he hq hμε z hqz hz hμ h1
  have hv : logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) =
      logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) := by
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [hμ, hv]

end LargeCharacteristic.Mixed

end
