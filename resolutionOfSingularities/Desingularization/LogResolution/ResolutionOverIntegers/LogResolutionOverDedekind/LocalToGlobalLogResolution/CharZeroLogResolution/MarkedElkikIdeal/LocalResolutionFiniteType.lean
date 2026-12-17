import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SpecLogResolutionOfFiniteType
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncStalkIsomorphism

theorem localLogResolutionOfFiniteType_of_logResolutionOverField (hF : LogResolutionOverFieldOfGoodOffSupport.{u}) : LocalLogResolutionOfFiniteType.{u} := by
  intro κ D _ _ _ _ _ π ι _ ξ hR S' b J hb hJ
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing κ D
  have : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  let c : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of κ) :=
    Spec.map (CommRingCat.ofHom (algebraMap κ D))
  have : LocallyOfFiniteType c := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((idealSheafSpanSingleton π).comap b) :=
    isLocallyGeneratedByNonZeroDivisor_comap_idealSheafSpanSingleton b π hb.1 (by rw [coe_support_comap, hJ])
  have hpr : ∀ j y, (stalkIdeal (comapFamily (fun j => idealSheafSpanSingleton (ξ j)) b j) y).IsPrincipal := by
    intro j y
    show (stalkIdeal ((idealSheafSpanSingleton (ξ j)).comap b) y).IsPrincipal
    rw [stalkIdeal_comap, stalkIdeal_idealSheafSpanSingleton, Ideal.map_span, Set.image_singleton]
    exact ⟨_, rfl⟩
  have hgood : ∀ y, y ∉ ((idealSheafSpanSingleton π).comap b).support →
      IsSncAt ((idealSheafSpanSingleton π).comap b) (comapFamily (fun j => idealSheafSpanSingleton (ξ j)) b) y := by
    intro y hy
    have hy' : b.base y ∉ zeroLocus π := by
      rw [← SetLike.mem_coe, coe_support_comap, support_idealSheafSpanSingleton] at hy
      exact hy
    have : IsIso (b.stalkMap y) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hb y
        (by rw [← SetLike.mem_coe, hJ]; exact hy')
    exact isSncAt_comap_of_isIso_stalkMap b y _ _ (isSncAt_spec_of_isSncAwayFrom hR _ hy')
  exact hF κ S' (b ≫ c) ((idealSheafSpanSingleton π).comap b) hE ι (comapFamily (fun j => idealSheafSpanSingleton (ξ j)) b) hpr hgood

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
