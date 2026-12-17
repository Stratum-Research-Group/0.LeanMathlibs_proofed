import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ExistenceOfNormalizedBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.OpenImmersionComaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ideal_comap_eqToHom {X : Scheme.{u}} (K : X.IdealSheafData) (V W : X.affineOpens) (e : V.1 = W.1) :
    (K.ideal V).comap (X.presheaf.map (eqToHom e).op).hom = K.ideal W := by
  have h : V = W := Subtype.ext e
  subst h
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.comap_map_of_openImmersion {X Y : Scheme.{u}} (ι : X ⟶ Y) [IsOpenImmersion ι] [QuasiCompact ι]
    (K : X.IdealSheafData) : (K.map ι).comap ι = K := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  have H : IsAffineOpen (ι ⁻¹ᵁ (ι ''ᵁ U.1)) := by
    rw [Scheme.Hom.preimage_image_eq]
    exact U.2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_map _ _ _ H, Ideal.comap_comap, ← CommRingCat.hom_comp,
    Scheme.Hom.appIso_inv_app]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ideal_comap_eqToHom K ⟨_, H⟩ U (Scheme.Hom.preimage_image_eq ι U.1)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.OpenImmersionComaps
