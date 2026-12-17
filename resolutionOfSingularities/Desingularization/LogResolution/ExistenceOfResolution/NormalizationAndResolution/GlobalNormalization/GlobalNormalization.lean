import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.SmoothInCharacteristicZero
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.GlobalNormalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]
    (x : X) (hx : f.base x ∈ U) : IsIso (f.stalkMap x) := by
  have : IsOpenImmersion (f ∣_ U) := inferInstance
  have h : IsIso ((f ∣_ U).stalkMap (⟨x, hx⟩ : f ⁻¹ᵁ U)) := inferInstance
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f U ⟨x, hx⟩)).mp h

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.GlobalNormalization
