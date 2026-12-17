import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SecondStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ChainsFromIngredients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.chain_to_local_blowup_of_ingredients (hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u}) (hISj : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularIdealCanonical.{u}) (hEI : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExtendedIdealInvariant.{u})
    (hSA : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.FirstStageExists.{u}) (hCO : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsGood.{u}) (hCI : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsInvariant.{u}) :
    _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCentersOfChains.{u} := by
  intro hCh k _ _ p _ _ s j R V ξ hξ
  obtain ⟨W, hW, hWd, a, w, haw, 𝔞, hch⟩ := hCh k p s j R V ξ hξ
  obtain ⟨n, mc, gens, par, col, NC, hc⟩ := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chainAt_iff_exists_isChartChain R W hW w 𝔞 _).1 hch
  obtain ⟨hw, -, -, -, h𝔞, -⟩ := id hc
  obtain ⟨Nj, Z, ν, σ, K2, KK₀, n', c0, e, hA⟩ := hSA k p s j R W hW w 𝔞 n mc gens par col NC hc
  obtain ⟨J, hJb, hJs, hJi⟩ :=
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.second_stage hSC hISj hEI p R W hW w hw 𝔞 _ h𝔞 (mc n) _ Nj Z ν σ K2 KK₀ n' c0 e hA
  obtain ⟨hcl, hun, hgood⟩ :=
    hCO k p s j R W hW w 𝔞 n mc gens par col NC hc Nj Z ν σ K2 KK₀ n' c0 e hA J hJb hJs
  have hEinv :=
    hCI k p s j R W hW w 𝔞 n mc gens par col NC hc Nj Z ν σ K2 KK₀ n' c0 e hA J hJb hJs hJi
  refine ⟨W, a, w, haw, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) _ col NC e J hJb, ⟨hJs, hcl, ?_, hun, hgood⟩,
    fun Y y hy b₁ b₂ hb₁ hb₂ => ⟨hJi Y y hy b₁ b₂ hb₁ hb₂, hEinv Y y hy b₁ b₂ hb₁ hb₂⟩⟩
  exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts_nonempty_finite (mc n) _ col NC e).subset fun c ⟨x, hx⟩ => ⟨_, hx⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ChainsFromIngredients
