import Desingularization.FunctorialResolution.ChainConstruction.ChartHeightBounds
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NormOfUnits
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {t : R}
  {Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop}

lemma exists_chart_point_of_point {A₁ : Type u} [CommRing A₁] [Algebra k A₁] {t₁ : A₁} {JS : Ideal A₁} {N : ℕ} {u : R} {u₁ : A₁}
    {Φ : Localization.Away u ≃+* Localization.Away u₁} (hC : IsValuativeChart t Bd t₁ JS N u u₁ Φ) {κ : Type u} [Field κ]
    [Algebra k κ] (hκ : IsAlgClosed κ) (η : R →ₐ[k] HahnRing κ) (hu : IsUnit ((η : R →+* HahnRing κ) u))
    (h0 : 0 < hahnNorm (η t)) (h1 : hahnNorm (η t) < 1) :
    ∃ y : Localization.Away u₁ →+* HahnRing κ, (∀ a, y (Φ (algebraMap R _ a)) = η a) ∧
      ∃ r, Bd κ η r ∧ r = sSup ((fun s => hahnNorm (y (algebraMap A₁ (Localization.Away u₁) s))) '' (JS : Set A₁)) := by
  let L := IsLocalization.Away.lift (S := Localization.Away u) u hu
  let y : Localization.Away u₁ →+* HahnRing κ := L.comp (Φ.symm : Localization.Away u₁ →+* Localization.Away u)
  have hya : ∀ a, y (Φ (algebraMap R _ a)) = η a := fun a => by
    show L (Φ.symm (Φ _)) = _
    rw [RingEquiv.symm_apply_apply]; exact IsLocalization.Away.lift_eq u hu a
  have hyk : ∀ c : k, y (algebraMap A₁ _ (algebraMap k A₁ c)) = algebraMap k (HahnRing κ) c := fun c => by
    rw [← hC.2.2.2.2.1 c, hya]; exact η.commutes c
  have hyt : y (algebraMap A₁ _ t₁) = η t := by rw [← hC.2.2.2.2.2.1, hya]
  obtain ⟨η', r, hη', hBd, hr⟩ := exists_point_norm_bound_on_chart hC hκ y hyk (hyt ▸ h0) (hyt ▸ h1)
  have : η' = η := AlgHom.ext fun a => (hη' a).trans (hya a)
  subst this
  exact ⟨y, hya, r, hBd, hr⟩

lemma height_le_bound_of_mem_integralClosure (huniq : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r r', Bd κ η r → Bd κ η r' → r = r')
    {A₁ : Type u} [CommRing A₁] [Algebra k A₁] {t₁ : A₁} {JS : Ideal A₁} {N : ℕ} {u : R} {u₁ : A₁}
    {Φ : Localization.Away u ≃+* Localization.Away u₁} (hC : IsValuativeChart t Bd t₁ JS N u u₁ Φ)
    {z : Localization.Away u₁} (hz : z ∈ integralClosureOfIdeal (JS.map (algebraMap A₁ (Localization.Away u₁)))) {w : R} {a : ℕ}
    (hw : Φ.symm z * algebraMap R _ u ^ a = algebraMap R _ w) :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ, IsUnit ((η : R →+* HahnRing κ) u) →
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r, Bd κ η r → hahnNorm (η w) ≤ r := by
  intro κ _ _ hκ η hu h0 h1 r hr
  obtain ⟨y, hya, r₀, hBd₀, hr₀⟩ := exists_chart_point_of_point hC hκ η hu h0 h1
  rw [huniq κ hκ η h0 h1 r r₀ hr hBd₀, hr₀]
  have hw' : η w = y z * η u ^ a := by
    rw [← hya w, ← hw]; simp only [map_mul, map_pow, RingEquiv.apply_symm_apply, hya]
  have hu' : IsUnit (η u) := hu
  rw [hw', hahnNorm_mul, norm_pow_eq, Desingularization.FunctorialResolution.ValuativeIdealBounds.norm_eq_one_of_isUnit hu', one_pow, mul_one]
  exact norm_le_of_mem_integralClosureIdeal y _ (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact hahnNorm_nonneg _)) (height_map_le_sSup y) hz

end Desingularization.FunctorialResolution.ChainConstruction
