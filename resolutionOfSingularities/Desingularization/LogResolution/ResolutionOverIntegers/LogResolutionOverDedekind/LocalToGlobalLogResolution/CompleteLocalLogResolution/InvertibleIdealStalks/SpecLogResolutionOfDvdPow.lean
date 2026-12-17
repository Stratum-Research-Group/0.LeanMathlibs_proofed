import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.SncIdealFamilyVerticalPrincipal
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace SncSubfamily

theorem germ_sectionsRingHom_eq_germ_top {T : Scheme.{u}} {B : Type u} [CommRing B] (g : T ⟶ Spec (CommRingCat.of B)) (U : T.Opens) (w : T)
    (hw : w ∈ U) (r : B) :
    (T.presheaf.germ U w hw).hom (sectionsRingHom g U r) = (T.presheaf.germ ⊤ w trivial).hom (sectionsRingHom g ⊤ r) := by
  simp only [sectionsRingHom, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, TopCat.Presheaf.germ_res_apply]
  have key := TopCat.Presheaf.germ_res T.presheaf (homOfLE (show (⊤ : T.Opens) ≤ g ⁻¹ᵁ ⊤ from le_top)) w trivial
  rw [← key]
  rfl

theorem stalkIdeal_comap_idealSheafSpanSingleton {T : Scheme.{u}} {B : Type u} [CommRing B] (g : T ⟶ Spec (CommRingCat.of B)) (π : B) (w : T) :
    stalkIdeal ((idealSheafSpanSingleton π).comap g) w = Ideal.span {(T.presheaf.germ ⊤ w trivial).hom (sectionsRingHom g ⊤ π)} := by
  unfold stalkIdeal
  apply le_antisymm
  · refine iSup₂_le fun U hU => ?_
    rw [idealSheafSpanSingleton_comap_ideal, Ideal.map_span, Set.image_singleton, germ_sectionsRingHom_eq_germ_top]
  · obtain ⟨U, hU, hwU, -⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show w ∈ (⊤ : T.Opens) from trivial)
    refine le_iSup₂_of_le (f := fun (V : T.affineOpens) (hV : w ∈ V.1) =>
      Ideal.map (T.presheaf.germ V.1 w hV).hom (((idealSheafSpanSingleton π).comap g).ideal V)) ⟨U, hU⟩ hwU ?_
    rw [idealSheafSpanSingleton_comap_ideal, Ideal.map_span, Set.image_singleton, germ_sectionsRingHom_eq_germ_top]

end SncSubfamily

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncSubfamily in
theorem specHasLogResolution_of_dvd_pow (hD : IsSncIdealFamilyOfVerticalPrincipal.{u}) : SpecHasLogResolutionOfDvdPow.{u} := by
  intro B _ π ι h I hdiv hL S' b J hJ hsupp
  obtain ⟨a, W, ρ, hbl, hsa, hG, hS⟩ := hL S' b J hJ hsupp
  refine ⟨a, W, ρ, hbl, hsa, fun y hy => hG y (isSncIdealFamily_comp_of_injective (fun j : I => j.1) Subtype.val_injective hy), fun w hw => ?_⟩
  refine hD (W.presheaf.stalk w) (stalkIdeal (((idealSheafSpanSingleton π).comap b).comap ρ) w) ι
    (fun i => stalkIdeal (((idealSheafSpanSingleton (h i)).comap b).comap ρ) w) I (hS w hw) fun i hi => ?_
  obtain ⟨c, hc⟩ := hdiv i hi
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, stalkIdeal_comap_idealSheafSpanSingleton, stalkIdeal_comap_idealSheafSpanSingleton]
  refine ⟨⟨_, rfl⟩, c, ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, ← map_pow, ← map_pow]
  exact map_dvd _ (map_dvd _ hc)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
