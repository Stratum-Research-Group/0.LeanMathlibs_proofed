import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.LocalInvariant.LengthBounds

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

theorem length_quotient_pow_tendsto {κ : Type*} [Field κ] {n : ℕ} (M : Type*) [AddCommGroup M]
    [Module (MvPowerSeries (Fin n) κ) M] [Module.Finite (MvPowerSeries (Fin n) κ) M] :
    Filter.Tendsto
      (fun j : ℕ => ((Module.length (MvPowerSeries (Fin n) κ)
        (M ⧸ (maximalIdeal (MvPowerSeries (Fin n) κ) ^ j • (⊤ : Submodule (MvPowerSeries (Fin n) κ) M)))).toNat : ℝ) /
          (j : ℝ) ^ n)
      Filter.atTop
      (nhds ((genericRank (MvPowerSeries (Fin n) κ) M : ℝ) / (n.factorial : ℝ))) := by
  let _ : Module κ M := Module.compHom M (algebraMap κ (MvPowerSeries (Fin n) κ))
  have : IsScalarTower κ (MvPowerSeries (Fin n) κ) M :=
    ⟨fun a b m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hl : ∀ j : ℕ, Module.length (MvPowerSeries (Fin n) κ)
      (M ⧸ (maximalIdeal (MvPowerSeries (Fin n) κ) ^ j • (⊤ : Submodule (MvPowerSeries (Fin n) κ) M))) =
      Module.length κ (M ⧸ (lengthBoundsOrderIdeal (Fin n) κ j • ⊤ :
        Submodule (MvPowerSeries (Fin n) κ) M)) := by
    intro j
    rw [lengthBounds_maximalIdeal_eq_span, lengthBounds_pow_span_X_eq_orderIdeal]
    exact lengthBounds_length_eq_length_field _
  have h := lengthBounds_tendsto (σ := Fin n) (κ := κ) M
  rw [Fintype.card_fin] at h
  simpa only [hl] using h

theorem length_eq_finrank_mul_length {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    (E : Type*) [AddCommGroup E] [Module B E] [Module A E] [IsScalarTower A B E]
    (hE : Module.length B E ≠ ⊤) :
    Module.length A E =
      (Module.finrank (ResidueField A) (ResidueField B) : ℕ∞) * Module.length B E := by
  rw [IsLocalRing.length_restrictScalars A B E, Module.length_eq_finrank, mul_comm]

end LocalInvariant

end LargeCharacteristic

end
