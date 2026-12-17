import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkMapKernel
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMapSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_stalkMap_of_eq_ofIdealTop_span_singleton {X : Scheme.{u}} (g : Γ(X, ⊤)) (I : X.IdealSheafData)
    (hI : I = Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) (z : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap z).hom =
      Ideal.span {(X.presheaf.germ ⊤ (I.subschemeι z) trivial).hom g} := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (I.subschemeι z)) isOpen_univ
  have hid : I.ideal ⟨V, hV⟩ = (Ideal.span {g}).map (X.presheaf.map (homOfLE le_top).op).hom := by
    subst hI
    rfl
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_subschemeι_stalkMap_eq_map_germ I z ⟨V, hV⟩ hzV, hid, Ideal.map_map,
    ← CommRingCat.hom_comp, X.presheaf.germ_res, Ideal.map_span, Set.image_singleton]

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMapSupplement
