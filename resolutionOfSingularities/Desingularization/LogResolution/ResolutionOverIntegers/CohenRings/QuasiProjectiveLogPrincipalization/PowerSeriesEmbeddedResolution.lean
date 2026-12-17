import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CohenFiniteForm
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace GlobalSectionsMap

variable {Λ B : Type u} [CommRing Λ] [CommRing B]

noncomputable def globalSectionsHom {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of Λ)) : Λ →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of Λ)).inv.hom

theorem appTop_comp_specMap {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of Λ)) (ψ : B →+* Λ) :
    (f ≫ Spec.map (CommRingCat.ofHom ψ)).appTop.hom =
      ((globalSectionsHom f).comp ψ).comp (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ)
  have h2 : (Spec.map (CommRingCat.ofHom ψ)).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom ≫ CommRingCat.ofHom ψ ≫
        (Scheme.ΓSpecIso (CommRingCat.of Λ)).inv := by
    rw [← Category.assoc, ← h]; simp
  rw [Scheme.Hom.comp_appTop, h2]
  rfl

theorem injective_appTop_comp_specMap {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of Λ)) (ψ : B →+* Λ)
    (hinj : Function.Injective ((Ideal.Quotient.mk (RingHom.ker (globalSectionsHom f))).comp ψ)) :
    Function.Injective (f ≫ Spec.map (CommRingCat.ofHom ψ)).appTop := by
  have hc : Function.Injective ((globalSectionsHom f).comp ψ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    apply hinj
    simp only [RingHom.comp_apply, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    simpa using hb
  have he : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).hom).1
  intro x y hxy
  have : (f ≫ Spec.map (CommRingCat.ofHom ψ)).appTop.hom x =
      (f ≫ Spec.map (CommRingCat.ofHom ψ)).appTop.hom y := hxy
  rw [appTop_comp_specMap] at this
  exact he (hc this)

theorem comp_specMap_base_closedPoint [IsLocalRing Λ] [IsLocalRing B] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of Λ)) (ψ : B →+* Λ)
    [IsLocalHom ψ] (x : X) (hx : f.base x = IsLocalRing.closedPoint Λ) :
    (f ≫ Spec.map (CommRingCat.ofHom ψ)).base x = IsLocalRing.closedPoint B := by
  have : IsLocalHom (CommRingCat.ofHom ψ).hom := by simpa using (inferInstance : IsLocalHom ψ)
  rw [Scheme.Hom.comp_apply, hx]
  exact Spec_closedPoint

theorem ker_globalSectionsHom_isPrime {X : Scheme.{u}} (hX : IsIntegral X) (f : X ⟶ Spec (CommRingCat.of Λ)) :
    (RingHom.ker (globalSectionsHom f)).IsPrime := by
  have := hX
  exact RingHom.ker_isPrime _

theorem globalSectionsHom_natCast {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of Λ)) (n : ℕ) :
    globalSectionsHom f (n : Λ) = (n : Γ(X, ⊤)) := map_natCast _ n

end GlobalSectionsMap
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
