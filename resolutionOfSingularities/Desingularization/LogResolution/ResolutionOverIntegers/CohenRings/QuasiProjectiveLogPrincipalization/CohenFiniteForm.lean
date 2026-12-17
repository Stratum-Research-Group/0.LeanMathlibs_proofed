import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationAllBases
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def CohenFiniteFormMixedChar (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCohenRing p κ O →
  ∀ (m : ℕ) (q : Ideal (MvPowerSeries (Fin m) O)), q.IsPrime → (p : MvPowerSeries (Fin m) O) ∉ q →
    ∃ (d : ℕ) (ψ : MvPowerSeries (Fin d) O →+* MvPowerSeries (Fin m) O), IsLocalHom ψ ∧
      Function.Injective ((Ideal.Quotient.mk q).comp ψ) ∧ ((Ideal.Quotient.mk q).comp ψ).Finite

def QuasiProjectiveCompFinite : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] (ψ : B →+* A) (q : Ideal A), ((Ideal.Quotient.mk q).comp ψ).Finite →
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsQuasiProjectiveOver f →
    (∀ a ∈ q, f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) = 0) →
    IsQuasiProjectiveOver (f ≫ Spec.map (CommRingCat.ofHom ψ))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
