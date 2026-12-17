import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.StalkMapDivisibility
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.stalkMap_germ_top {V V' : Scheme.{u}} (g : V' ⟶ V) (x' : V') (f : Γ(V, ⊤)) :
    g.stalkMap x' (V.presheaf.germ ⊤ (g.base x') trivial f) = V'.presheaf.germ ⊤ x' trivial (g.appTop f) :=
  g.germ_stalkMap_apply ⊤ x' trivial f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.dvd_of_associated_stalkMap_of_smooth {V V' : Scheme.{u}} (g : V' ⟶ V) (hsm : Smooth g) (x' : V')
    (m n : V.presheaf.stalk (g.base x')) (h : Associated (g.stalkMap x' m) (g.stalkMap x' n)) : n ∣ m := by
  have := hsm
  algebraize [(g.stalkMap x').hom]
  have : Module.FaithfullyFlat (V.presheaf.stalk (g.base x')) (V'.presheaf.stalk x') :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap g x') (g.toLRSHom.prop x')
  have hmem : m ∈ Ideal.comap (algebraMap (V.presheaf.stalk (g.base x')) (V'.presheaf.stalk x'))
      (Ideal.map (algebraMap (V.presheaf.stalk (g.base x')) (V'.presheaf.stalk x')) (Ideal.span {n})) := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact h.symm.dvd
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton] at hmem
  exact hmem

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothStalkMaps.StalkMapDivisibility
