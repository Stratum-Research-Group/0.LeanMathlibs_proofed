import Desingularization.FunctorialResolution.ChartRegularity.PointsOverCharts
import Desingularization.FunctorialResolution.ChartRegularity.StalkIsomorphisms
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.AffineChartEquiv
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NormalStalks
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PrincipalityOffCenter.GermsAndStalks
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.GoodSetups.Principality
open AlgebraicGeometry CategoryTheory

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
private theorem input_ideal_principal_at_chart_prime (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X]
    (𝔞 : Ideal Γ(W.variety.X, ⊤)) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞) (f : Γ(W.variety.X, ⊤)) (hf : f ∈ 𝔞)
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f)) [𝔓.IsPrime]
    (h𝔓 : ¬ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map
      (algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f)) ≤ 𝔓)) :
    ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔓),
      (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime 𝔓)) =
        Ideal.span {g} := by
  haveI := W.variety.reduced
  haveI := W.variety.lft
  haveI : IsLocallyNoetherian W.variety.X := LocallyOfFiniteType.isLocallyNoetherian W.variety.s
  haveI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isLocallyNoetherian R W j
  haveI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isReduced R W j
  obtain ⟨N, ν, hfin, hnorm, ⟨U, hUd, hUi, hUp⟩, hNBl⟩ := hN
  have hci := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_affine_chart_ringEquiv (ν ≫ (R.tower W).p j) 𝔞 hNBl f hf
  obtain ⟨V', hV', Φ, hΦ⟩ := hci
  have hgex : ∃ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W,
      algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f) g ∉ 𝔓 := by
    by_contra hcon
    apply h𝔓
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    by_contra hx'
    exact hcon ⟨x, hx, hx'⟩
  obtain ⟨g, hgIS, hg𝔓⟩ := hgex
  have hx := _root_.Desingularization.FunctorialResolution.ChartRegularity.fromSpec_mem_basicOpen (ν ≫ (R.tower W).p j) hV' Φ hΦ 𝔓 g hg𝔓
  have hx' : (R.tower W).p j (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) ∈ W.variety.X.basicOpen g := by
    rw [← Scheme.Hom.comp_apply]
    exact hx
  have hiso := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.isIso_restrict_of_normal_stalks ν ⟨hfin, hnorm, U, hUd, hUi, hUp⟩
    ((R.tower W).p j ⁻¹ᵁ W.variety.X.basicOpen g) (fun y hy => by
      have hGy := _root_.Desingularization.FunctorialResolution.ChartRegularity.isGoodAt_of_mem_basicOpen R W g hgIS y hy
      obtain ⟨hreg, -⟩ := hGy
      exact ⟨_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _, _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩)
  have hstk := _root_.Desingularization.FunctorialResolution.ChartRegularity.isIso_stalkMap_of_isIso_restrict ν _ hiso _ hx'
  have hG := _root_.Desingularization.FunctorialResolution.ChartRegularity.isGoodAt_of_mem_basicOpen R W g hgIS _ hx'
  obtain ⟨hreg, m, zY, hG2⟩ := hG
  have hG3 := hG2.2.2.2.1
  obtain ⟨Uy, fy, hyU, hfy, hIU⟩ := hG3
  exact _root_.Desingularization.FunctorialResolution.PrincipalityOffCenter.exists_principal_generator_of_stalk_iso ν ((R.tower W).p j) hV' Φ hΦ 𝔓 W.ideal hstk (_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _)
    Uy fy hyU hfy hIU

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.input_ideal_locally_principal_off_center : _root_.Desingularization.FunctorialResolution.GoodSetups.InputIdealLocallyPrincipalOffCenter.{u} := by
  intro k _ _ p _ _ s j R W hW 𝔞 hN f hf 𝔓 _ h𝔓
  haveI := hW
  exact input_ideal_principal_at_chart_prime R W 𝔞 hN f hf 𝔓 h𝔓

end

end Desingularization.FunctorialResolution.GoodSetups.Principality
