import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.BlowupCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.FlatPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularNormalizedBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_regular_normalizedBlowup_of_charts (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NormalizedBlowupRegularOfLocal.{u} p := by
  intro j R W w _hS XX q hq ch Jf hsupp hB
  obtain ⟨⟨-, -, -, -, -, -, hXnorm, -⟩, -, hEC, -, hregXX⟩ := hq
  obtain ⟨Bl, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf XX Jf
  have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b Jf := hb
  have hreg : ∀ x : Bl, b x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsRegularLocalRing (Bl.presheaf.stalk x) := by
    intro x hx
    by_cases hZ : b x ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support
    · obtain ⟨k, z, hz⟩ := Set.mem_iUnion.1 (ch.cover ⟨hZ, hx⟩)
      obtain ⟨B, bk, hbk, hBreg⟩ := hB k
      have := ch.flat k
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.isRegularLocalRing_of_blowup_chart hb' (ch.ι k) (ch.stalk k) hbk hBreg x z hz.symm
    · have hJ : b x ∉ Jf.support := fun h => hZ (hsupp h).1
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.isIso_stalkMap_away_from_center hb' x hJ
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_iff_of_isIso_stalkMap b x).1 (hregXX (b x) hZ)
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Bl := by
    intro x
    by_cases hJ : b x ∈ Jf.support
    · have := hreg x (hsupp hJ).2
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.isIso_stalkMap_away_from_center hb' x hJ
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.normal_stalk_of_isIso_stalkMap b x (hXnorm (b x))
  refine ⟨Bl, b, ⟨Bl, b, 𝟙 Bl, hb', Category.id_comp _, inferInstance, hnorm, ⊤, ?_, inferInstance, ?_⟩,
    hreg, ?_⟩
  · simp
  · simp
  · rw [Jf.support.isClosed.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupRegularity.interior_support_eq_empty_of_isEffectiveCartier _ hEC
    have : x ∈ interior (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) :=
      interior_mono (fun y hy => (hsupp hy).1) hx
    rw [h0] at this
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularNormalizedBlowups
