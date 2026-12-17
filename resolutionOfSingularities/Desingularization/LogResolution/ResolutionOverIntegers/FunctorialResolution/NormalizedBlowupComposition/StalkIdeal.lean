import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.AffineSpace
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal

lemma germ_appLE_eq_stalkMap_germ {X Y : Scheme.{u}} (φ : X ⟶ Y) (O : Y.Opens) (V : X.Opens) (hle : V ≤ φ ⁻¹ᵁ O) (r : X)
    (hr : r ∈ V) (t : Γ(Y, O)) :
    X.presheaf.germ V r hr ((φ.appLE O V hle).hom t) =
      (φ.stalkMap r).hom (Y.presheaf.germ O (φ r) (show φ r ∈ O from hle hr) t) := by
  rw [Scheme.Hom.germ_stalkMap_apply φ O r (hle hr) t]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal
