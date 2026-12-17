import LargeCharacteristic.Descent.GenericRankCompletion
import LargeCharacteristic.Descent.GenericInitialSystem
import LargeCharacteristic.ClassDD

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

namespace GenericData

universe u

variable {B : Type u} [CommRing B] [IsNoetherianRing B] (D : GenericData B)

theorem genericInvAlpha_liftU_eq (κ : Type*) [Field κ] (f : ℕ) (w : MvPowerSeries (Fin f) κ) :
    genericInitialLiftU κ D.e f w = genericRankRees_ren D κ f w := by
  rw [genericRankRees_ren, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPowerSeries.rename_eq_subst, genericInitialLiftU, MvPowerSeries.substAlgHom_apply]
  rfl

theorem genericInvAlpha_exists [D.P.IsPrime] (z : Ideal B) [z.IsPrime] {f : ℕ}
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i)))) :
    ∃ α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))),
      Function.Injective α ∧ ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b) ∈
        D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
          (algebraMap B (Localization.AtPrime z))) := by
  have hmap : (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
      (algebraMap B (Localization.AtPrime z)) = algebraMap B (Completion (Localization.AtPrime z)) :=
    (IsScalarTower.algebraMap_eq _ _ _).symm
  let Z : FiniteProjection D (Completion (Localization.AtPrime z))
      (ResidueField (Completion (Localization.AtPrime z))) f :=
    { ψ := φ
      injective := hφ.injective
      finite := hφ.finite
      map_X := fun j => by rw [hY j, ← RingHom.comp_apply, hmap]
      surjective := by
        rw [← hmap]
        exact hsurj }
  have : Module.Flat B (Completion (Localization.AtPrime z)) := genericRankRees_completion_flat z
  refine ⟨Z.alpha, Z.alpha_injective, fun b => ?_⟩
  rw [hmap, genericInvAlpha_liftU_eq,
    ← IsScalarTower.algebraMap_apply B (Localization.AtPrime z) (Completion (Localization.AtPrime z)) b]
  exact Z.alpha_spec b

end GenericData

end Descent

end LargeCharacteristic

end
