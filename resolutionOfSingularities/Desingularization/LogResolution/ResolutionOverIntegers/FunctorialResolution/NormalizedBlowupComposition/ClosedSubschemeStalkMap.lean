import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkMapKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel

theorem ker_subschemeι_stalkMap_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (z : I.subscheme)
    (V : X.affineOpens) (hz : I.subschemeι z ∈ (V : X.Opens)) :
    RingHom.ker (I.subschemeι.stalkMap z).hom =
      (I.ideal V).map (X.presheaf.germ V.1 (I.subschemeι z) hz).hom := by
  have hW : IsAffineOpen (I.subschemeι ⁻¹ᵁ V.1) := V.2.preimage I.subschemeι
  have hs : Function.Surjective (I.subschemeι.appLE V.1 (I.subschemeι ⁻¹ᵁ V.1) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact I.subschemeι_app_surjective V
  rw [ker_stalkMap_eq_map_germ_ker_appLE I.subschemeι z V.1 V.2 _ hW hz le_rfl hs, ← Scheme.Hom.app_eq_appLE,
    Scheme.IdealSheafData.ker_subschemeι_app]

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel
