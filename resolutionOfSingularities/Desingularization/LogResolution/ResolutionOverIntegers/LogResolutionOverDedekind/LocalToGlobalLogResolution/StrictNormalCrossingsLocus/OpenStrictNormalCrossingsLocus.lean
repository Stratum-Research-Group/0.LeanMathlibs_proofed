import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NonNormalCrossingsLocusFiniteness
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem isOpenStrictNormalCrossingsLocusOfQuasiExcellent : IsOpenStrictNormalCrossingsLocusOfQuasiExcellent.{u} := by
  intro X Y _ f _ hX B
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U, hfyU, hQE⟩ := hX (f.base y)
  have : IsNoetherianRing Γ(X, U.1) := hQE.1
  let s : (f ⁻¹ᵁ U.1).toScheme ⟶ Spec Γ(X, U.1) := (f ∣_ U.1) ≫ U.2.isoSpec.hom
  have : LocallyOfFiniteType s := inferInstance
  have hO := StrictNormalCrossingsLocusOpen.isOpen_setOf_isStrictNormalCrossingsDivisorAt Γ(X, U.1) hQE.2.2 s
    (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (f ⁻¹ᵁ U.1).ι B))
  refine ⟨(f ⁻¹ᵁ U.1).ι.base ''
      {v | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (f ⁻¹ᵁ U.1).ι B)) v}, ?_,
    (f ⁻¹ᵁ U.1).ι.isOpenEmbedding.isOpenMap _ hO, ?_⟩
  · rintro z ⟨v, hv, rfl⟩
    exact (strictNormalCrossingsAtIffOfIsIsoStalkMap _ _ (f ⁻¹ᵁ U.1).ι B v inferInstance).mp hv
  · let v0 : (f ⁻¹ᵁ U.1).toScheme := ⟨y, hfyU⟩
    exact ⟨v0, (strictNormalCrossingsAtIffOfIsIsoStalkMap _ _ (f ⁻¹ᵁ U.1).ι B v0 inferInstance).mpr hy, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
