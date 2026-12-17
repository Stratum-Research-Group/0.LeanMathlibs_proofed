import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
open AlgebraicGeometry CategoryTheory

universe u

section

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u} := fun _k _ _s j R W C m =>
  if h : ∃ φ : Spec (CommRingCat.of C) ⟶ (R.tower W).Y j,
      φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) then
    PrimeSpectrum.vanishingIdeal (show Set (PrimeSpectrum C) from ⇑(Classical.choose h) ⁻¹' (R.tower W).B j m)
  else ⊤

section

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCentersOfChains : Prop := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsChainPresentationEverywhere.{u} _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalLocalBlowupsExist.{u}

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
