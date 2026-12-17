import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.BasicOpenSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.LocalCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.StalkLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealLocalBaseChange
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.intrinsicIdealLocalBaseChange : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IntrinsicIdealLocalBaseChange.{u} := by
  intro j R W Y w y a ha J I₀ K s d hJ
  subst ha
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IsIntrinsicIdeal (J.comap (R.localSchemeMap a y)) (I₀.comap (R.localSchemeMap a y)) (K.comap (R.localSchemeMap a y)) s d
  obtain ⟨hYn, hYr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localNoetherianReduced j R Y y
  obtain ⟨hXn, hXr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localNoetherianReduced j R W (a.f y)
  haveI := a.smooth
  haveI : IsAffineHom (R.localSchemeMap a y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isAffineHom_localizationMap R a y
  have H := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.localizationMap_isPullback R a y
  set iY := pullback.snd ((R.T Y).p j) (Y.X.fromSpecStalk y)
  have hWeq : ∀ U : (R.localScheme W (a.f y)).affineOpens,
      R.localSchemeMap a y ⁻¹ᵁ (U : (R.localScheme W (a.f y)).Opens) ⊓ iY ⁻¹ᵁ ⊤ = R.localSchemeMap a y ⁻¹ᵁ U := by
    intro U
    rw [inf_eq_left]
    intro x _
    show iY x ∈ (⊤ : (Spec (Y.X.presheaf.stalk y)).Opens)
    trivial
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isIntrinsicIdeal_comap_of_cover (R.localSchemeMap a y) (fun U => R.localSchemeMap a y ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤)
    (fun U => inf_le_left) (fun U => by rw [hWeq]; exact U.2.preimage _) ?_ ?_ J I₀ K s d hJ
  · intro y'
    obtain ⟨U, hU, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (x := R.localSchemeMap a y y')
      (U := (⊤ : (R.localScheme W (a.f y)).Opens)) trivial
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [hWeq]
    exact hmem
  · intro U
    haveI := IsLocallyNoetherian.component_noetherian U
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_appLE_of_isPullback H U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isLocalizationOfSmooth_specMap_appLE _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isLocalizationOfSmooth_stalkMap a.f y) _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealLocalBaseChange
