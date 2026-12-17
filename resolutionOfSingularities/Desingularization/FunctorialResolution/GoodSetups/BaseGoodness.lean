import Desingularization.FunctorialResolution.ChartRegularity.ChartMaps
import Desingularization.FunctorialResolution.ChartRegularity.PointsOverCharts
import Desingularization.FunctorialResolution.ChartRegularity.StalkIsomorphisms
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.AffineChartEquiv
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NormalStalks
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.GoodSetups.BaseGoodness
open AlgebraicGeometry CategoryTheory

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.regular_at_chart_prime (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X]
    (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤))
    (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡) (f : Γ(W.variety.X, ⊤)) (hf : f ∈ 𝔞)
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f)) [𝔓.IsPrime]
    (h𝔓 : ¬ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map
      (algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f)) ≤ 𝔓)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime 𝔓) 𝔞 𝔡 d := by
  haveI := W.variety.reduced
  haveI := W.variety.lft
  haveI : IsLocallyNoetherian W.variety.X := LocallyOfFiniteType.isLocallyNoetherian W.variety.s
  haveI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isLocallyNoetherian R W j
  haveI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced R W j
  obtain ⟨N, ν, hfin, hnorm, ⟨U, hUd, hUi, hUp⟩, hNBl, hcol⟩ := hP
  obtain ⟨V', hV', Φ, hΦ⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_affine_chart_ringEquiv (ν ≫ (R.tower W).p j) 𝔞 hNBl f hf
  have hgex : ∃ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W,
      algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f) g ∉ 𝔓 := by
    by_contra hcon
    apply h𝔓
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    by_contra hx'
    exact hcon ⟨x, hx, hx'⟩
  obtain ⟨g, hgIS, hg𝔓⟩ := hgex
  have hBcl : ∀ m, IsClosed ((R.tower W).B j m) := by
    obtain ⟨G, -, -, hall⟩ := R.tower_admissible W
    exact (hall j).2.2.2.2.2.2.2.1
  have hx := _root_.Desingularization.FunctorialResolution.ChartRegularity.fromSpec_mem_basicOpen (ν ≫ (R.tower W).p j) hV' Φ hΦ 𝔓 g hg𝔓
  have hx' : (R.tower W).p j (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) ∈ W.variety.X.basicOpen g := by
    rw [← Scheme.Hom.comp_apply]
    exact hx
  have hiso := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.isIso_restrict_of_normal_stalks ν ⟨hfin, hnorm, U, hUd, hUi, hUp⟩
    ((R.tower W).p j ⁻¹ᵁ W.variety.X.basicOpen g) (fun y hy => by
      obtain ⟨hreg, -⟩ := _root_.Desingularization.FunctorialResolution.ChartRegularity.isGoodAt_of_mem_basicOpen R W g hgIS y hy
      exact ⟨_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _, _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩)
  have hstk := _root_.Desingularization.FunctorialResolution.ChartRegularity.isIso_stalkMap_of_isIso_restrict ν _ hiso _ hx'
  obtain ⟨hreg, m, zY, hzY, hdimY, ⟨σ, hσ, hσB⟩, -⟩ := _root_.Desingularization.FunctorialResolution.ChartRegularity.isGoodAt_of_mem_basicOpen R W g hgIS _ hx'
  exact _root_.Desingularization.FunctorialResolution.ChartRegularity.isMonomialRegular_at_stalk ν ((R.tower W).p j) hV' Φ hΦ 𝔓 𝔞 f (_root_.Desingularization.FunctorialResolution.ChartRegularity.map_chart_eq_span 𝔞 f hf) 𝔡 d
    (fun D => (R.tower W).B j (cidx D)) (fun D => hBcl _) hcol hstk hreg m zY hzY hdimY
    (fun D h => σ ⟨cidx D, h⟩) (fun D D' h h' heq => cidx.injective (congrArg Subtype.val (hσ heq)))
    (fun D h => hσB ⟨cidx D, h⟩)

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.regular_off_center_of_pushed : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodOffCenterOfPushed.{u} := by
  intro k _ _ p _ _ s j R W hW 𝔞 r cidx d 𝔡 hP f hf 𝔓 _ h𝔓
  haveI := hW
  exact _root_.Desingularization.FunctorialResolution.ChartRegularity.regular_at_chart_prime R W 𝔞 cidx d 𝔡 hP f hf 𝔓 h𝔓

end

end Desingularization.FunctorialResolution.GoodSetups.BaseGoodness
