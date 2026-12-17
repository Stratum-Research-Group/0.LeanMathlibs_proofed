import LargeCharacteristic.Mixed.LogDescent.Defs
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RingHom.Flat

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem awayToCompletion_exists_flat {B : Type u} [CommRing B] (t : B) (z : Ideal B) [z.IsPrime]
    (htz : t ∉ z) [IsNoetherianRing (Localization.AtPrime z)] :
    ∃ φ : Localization.Away t →+* logCompletion (Localization.AtPrime z),
      φ.comp (algebraMap B (Localization.Away t)) =
        (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))).comp
          (algebraMap B (Localization.AtPrime z)) ∧ φ.Flat := by
  have hle : Submonoid.powers t ≤ z.primeCompl := by
    rw [Submonoid.powers_le]
    exact htz
  let _ : Algebra (Localization.Away t) (Localization.AtPrime z) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers t) z.primeCompl hle
  have _ : IsScalarTower B (Localization.Away t) (Localization.AtPrime z) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ (Submonoid.powers t) z.primeCompl hle
  have _ : IsLocalization (z.primeCompl.map (algebraMap B (Localization.Away t)))
      (Localization.AtPrime z) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ (Submonoid.powers t) z.primeCompl hle
  have _ : Module.Flat (Localization.Away t) (Localization.AtPrime z) :=
    IsLocalization.flat _ (z.primeCompl.map (algebraMap B (Localization.Away t)))
  have h1 : (algebraMap (Localization.Away t) (Localization.AtPrime z)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have h2 : (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  refine ⟨(algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))).comp
      (algebraMap (Localization.Away t) (Localization.AtPrime z)), ?_, h1.comp h2⟩
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]

end LargeCharacteristic.Mixed

end
