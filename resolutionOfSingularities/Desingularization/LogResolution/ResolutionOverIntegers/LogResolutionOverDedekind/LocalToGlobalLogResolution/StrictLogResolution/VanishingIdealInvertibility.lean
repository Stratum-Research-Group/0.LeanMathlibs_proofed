import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.InvertibleOnStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtOfNormalCrossingsAt
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace ParameterProductNonZeroDivisor

theorem prod_mem_nonZeroDivisors_of_isRegularParameterSystem {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) (J : Finset (Fin n)) :
    ∏ i ∈ J, r i ∈ nonZeroDivisors R := by
  have : IsDomain R := inferInstance
  refine Submonoid.prod_mem _ ?_
  intro i _
  exact mem_nonZeroDivisors_of_ne_zero (GlobalToLocalStrictNormalCrossings.prime_of_isRegularParameterSystem r h i).ne_zero

end ParameterProductNonZeroDivisor

theorem vanishingIdealIsInvertibleAtStrictNormalCrossings : VanishingIdealIsInvertibleAtStrictNormalCrossings.{u} := by
  intro X _ B x hx
  obtain ⟨hreg, U, hxU, n, f, J, hr, hD⟩ := hx
  have := hreg
  refine ⟨∏ i ∈ J, (X.presheaf.germ U.1 x hxU).hom (f i), ParameterProductNonZeroDivisor.prod_mem_nonZeroDivisors_of_isRegularParameterSystem _ hr J, ?_⟩
  rw [ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ _ x U hxU, hD, Ideal.map_span, Set.image_singleton, map_prod]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings
