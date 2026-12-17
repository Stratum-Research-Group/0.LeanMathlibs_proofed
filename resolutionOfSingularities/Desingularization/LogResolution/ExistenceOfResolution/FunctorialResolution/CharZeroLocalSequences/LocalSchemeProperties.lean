import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfullyFlatLocalMaps
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.LocalSchemeProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.local_scheme_properties : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.LocalSchemeProperties.{u} := by
  intro j R V ξ hg _
  obtain ⟨hN, hR⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localNoetherianReduced j R V ξ
  refine ⟨hN, hR, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localClosedFiberNowhereDense j R V ξ hg, fun Y y _ a ha => ?_⟩
  subst ha
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.flat_localSchemeMap R a y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.surjective_localSchemeMap R a y⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.LocalSchemeProperties
