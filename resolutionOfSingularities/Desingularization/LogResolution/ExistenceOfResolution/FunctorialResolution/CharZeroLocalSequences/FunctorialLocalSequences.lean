import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.FunctorialLocalSequences
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.exists_functorial_local_sequences (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.LocalSchemeProperties.{u}) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.ExistsCompatibleLocalSequences.{u}) (hE1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.CentersOverNonRegularOfFlatPreimmersion.{u}) (hE2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.NonRegularLocusInClosedFiber.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.ExistsFunctorialLocalSequences.{u} := by
  intro j R
  obtain ⟨Q, H, ι, S, hS⟩ := hS j R
  refine ⟨S, fun V ξ hg hc => ?_⟩
  obtain ⟨hN, hR, hD, hA'⟩ := hA j R V ξ hg hc
  obtain ⟨hfl, hpre, hpb, hHn0, hHc, hHn, hne, htop, hfun⟩ := hS V ξ hg hc
  obtain ⟨hc1, hn1⟩ := hE1 (ι V ξ) (S V ξ) (H V) hpb hHn0 hHc hHn
  refine ⟨hN, hR, hD, htop, ?_, hn1, ?_⟩
  · intro i hi x hx
    exact hE2 j R V ξ hg hc (hc1 i hi x hx)
  · intro Y y hy a ha
    obtain ⟨hf, hsurj⟩ := hA' Y y hy a ha
    refine ⟨hf, hfun Y y hy a ha, fun i hi => ?_⟩
    obtain ⟨x, hx⟩ := hne i hi
    have hs : Surjective (pullback.snd (R.localSchemeMapOfEq a y ξ ha) ((S V ξ).projectionToBase i)) := by
      have := hsurj
      infer_instance
    obtain ⟨z, hz⟩ := hs.surj x
    refine ⟨z, ?_⟩
    rw [Scheme.IdealSheafData.support_comap]
    show (pullback.snd (R.localSchemeMapOfEq a y ξ ha) ((S V ξ).projectionToBase i)).base z ∈
      ((S V ξ).center i).support
    rw [hz]
    exact hx

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.FunctorialLocalSequences
