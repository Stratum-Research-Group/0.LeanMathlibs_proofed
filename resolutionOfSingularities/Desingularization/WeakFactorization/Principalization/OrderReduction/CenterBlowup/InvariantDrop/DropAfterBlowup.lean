import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.ResidualDegreeDrop
import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.FinsumBound
import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPointUniqueness
import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.RoundFromInvariantDrop
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem invariant_attained {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P0 : LogMonomialPresentation π II R) :
    ∃ P : LogMonomialPresentation π II R, residualOrder π II R = residualDegree P := by
  have hne : ({d | ∃ P : LogMonomialPresentation π II R, d = residualDegree P} : Set ℕ).Nonempty := ⟨_, P0, rfl⟩
  obtain ⟨P, hP⟩ := Nat.sInf_mem hne
  exact ⟨P, hP⟩

theorem invariant_le_residualDegree {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : residualOrder π II R ≤ residualDegree P := by
  show sInf {d | ∃ P : LogMonomialPresentation π II R, d = residualDegree P} ≤ residualDegree P
  exact Nat.sInf_le ⟨P, rfl⟩

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

private theorem one_le_residualDegree_of_generic (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (h3 : ResidualPrincipalInput X π II ρ₀) {R : Subalgebra k K} (hRg : R ∈ nonMonomialLocusGenericPoints X π II ρ₀)
    (P : LogMonomialPresentation π II R) : 1 ≤ residualDegree P := by
  obtain ⟨hr, hsurj⟩ := (hGC K X π II ρ₀ h3).1 R hRg P
  obtain ⟨⟨hX, -, -, hPrin, -⟩, hNE, -⟩ := h3
  have hRX : R ∈ X := hRg.1
  have hloc : InNonMonomialLocus π II ρ₀ R := hRg.2.1
  have hi : 0 < P.coordinates.r := by omega
  have hall : ∀ a : Fin P.coordinates.r, a = ⟨0, hi⟩ := fun a => Fin.ext (by
    show a.val = 0
    have := a.isLt
    omega)
  have hA : ∀ j, j ∈ hullIndices P := by
    intro j
    obtain ⟨j', hj', hj'e⟩ := hsurj (P.unit j)
    rwa [P.unit_injective hj'e] at hj'
  obtain ⟨m, hm, hgen, hmin⟩ :=
    Desingularization.WeakFactorization.Principalization.IntrinsicExponents.exists_minimal_generator hX hRX P (hPrin R hRX)
  have hm0 : m ∉ P.initialSize :=
    Desingularization.WeakFactorization.Principalization.IntrinsicExponents.minimal_exponent_notMem_zeroPart hX hRX P hgen hloc.1
  have hμ : ∃ j, m ∈ P.size j := by
    have hm' : m ∈ P.initialSize ∪ ⋃ j, P.size j := hm
    rcases hm' with h | h
    · exact absurd h hm0
    · simpa using h
  obtain ⟨b0, -, -, h1, h2⟩ :=
    residualDegree_lower_bound P hall hA (fun b hb => hmin b hb) hμ hm0 (hNE R hRX hloc P)
  omega

theorem invariant_pos_at_center (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀)
    (hG : GoodCenter X π II ρ₀ C) {R : Subalgebra k K} (hRg : R ∈ nonMonomialLocusGenericPoints X π II ρ₀) (h1 : (1 : K) ∉ C R) :
    1 ≤ residualOrder π II R := by
  have hLM : IsLogMonomial π II X := by
    obtain ⟨⟨-, -, hLM, -⟩, -⟩ := h3
    exact hLM
  obtain ⟨P0⟩ := hLM R hRg.1
  obtain ⟨P, hP⟩ := invariant_attained P0
  rw [hP]
  exact one_le_residualDegree_of_generic hGC h3 hRg P

theorem invariant_lt_over_center (hU : HypothesesPreservedByBlowup k) (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (h3 : ResidualPrincipalInput X π II ρ₀) (hG : GoodCenter X π II ρ₀ C) {z R : Subalgebra k K}
    (hz : z ∈ nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀) (hR : R ∈ X) (h1 : (1 : K) ∉ C R)
    (hd : _root_.Desingularization.LogRegularModels.Dominates z R) :
    R ∈ nonMonomialLocusGenericPoints X π II ρ₀ ∧ residualOrder (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) z + 1 ≤ residualOrder π II R := by
  have hLM : IsLogMonomial π II X := by
    obtain ⟨⟨-, -, hLM, -⟩, -⟩ := h3
    exact hLM
  obtain ⟨P0⟩ := hLM R hR
  have hloc := (hG.2.2 R hR h1).1
  have hGen := (generic_point_chart hU hGC h3 hG hz hR h1 hd P0).1
  refine ⟨(hGC K X π II ρ₀ h3).2 R hR hloc ⟨P0, hGen⟩, ?_⟩
  obtain ⟨P, hP⟩ := invariant_attained P0
  obtain ⟨P', hP'⟩ := residualDegree_drop hU hGC h3 hG hz hR h1 hd P
  have hle := invariant_le_residualDegree P'
  rw [hP]
  omega

private theorem centerPoint_eq_of_one_mem {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
    (hC : IsPermissibleCenter X π C) {z : Subalgebra k K} (hz : z ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C)
    (h1 : (1 : K) ∈ C (centerPoint X z)) : z ∈ X ∧ (1 : K) ∈ C z ∧ centerPoint X z = z := by
  obtain ⟨hcX, hcd⟩ := centerPoint_spec (C := C) hz
  have hloc := (Desingularization.WeakFactorization.MonomialTowers.TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hz).1
  rcases Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.mem_blowup_cases
      (Desingularization.WeakFactorization.LogChartChanges.snc_normalizedBlowup_of_permissible k) hX hC hz with
    ⟨hzX, hz1⟩ | ⟨R, hRX, hR1, hRd⟩
  · refine ⟨hzX, hz1, ?_⟩
    have hzz : _root_.Desingularization.LogRegularModels.Dominates z z := And.intro le_rfl subset_rfl
    exact Desingularization.SemistableReduction.SchemeModels.ValuationCenters.eq_of_dominates_of_mem hX.is_variety hloc hcX hzX hcd hzz
  · have heq := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.eq_of_dominates_of_mem hX.is_variety hloc hRX hcX hRd hcd
    rw [heq] at hR1
    exact absurd h1 hR1

theorem centerPoint_invariant (hU : HypothesesPreservedByBlowup k) (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (h3 : ResidualPrincipalInput X π II ρ₀) (hG : GoodCenter X π II ρ₀ C) {z : Subalgebra k K}
    (hz : z ∈ nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀) :
    centerPoint X z ∈ nonMonomialLocusGenericPoints X π II ρ₀ ∧
      ((1 : K) ∈ C (centerPoint X z) → residualOrder (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) z ≤ residualOrder π II (centerPoint X z)) ∧
      ((1 : K) ∉ C (centerPoint X z) → residualOrder (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) z + 1 ≤ residualOrder π II (centerPoint X z)) := by
  have hX : SncSpace X π := by
    obtain ⟨⟨hX, -⟩, -⟩ := h3
    exact hX
  have hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II := by
    obtain ⟨⟨-, hII, -⟩, -⟩ := h3
    exact hII
  have hzB : z ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C := hz.1
  obtain ⟨hcX, hcd⟩ := centerPoint_spec (C := C) hzB
  by_cases h1 : (1 : K) ∈ C (centerPoint X z)
  · obtain ⟨hzX, hz1, hcz⟩ := centerPoint_eq_of_one_mem hX hG.1 hzB h1
    obtain ⟨hzg, hzo⟩ := mem_genericPoints_off_center hX hG.1 hII hz hzX hz1
    rw [hcz]
    exact ⟨hzg, fun _ => hzo.le, fun h => absurd hz1 h⟩
  · obtain ⟨hg, hlt⟩ := invariant_lt_over_center hU hGC h3 hG hz hcX h1 hcd
    exact ⟨hg, fun h => absurd h h1, fun _ => hlt⟩

theorem invariant_drops_after_blowup_of (hU : HypothesesPreservedByBlowup k) (hGC : GenericPointCharacterization k) (hI : GenericPointOverCenterUnique k) : InvariantDropsAfterBlowup k := by
  classical
  intro K _ _ X π II C ρ₀ m h3 hG hm hex
  have hX : SncSpace X π := by
    obtain ⟨⟨hX, -⟩, -⟩ := h3
    exact hX
  obtain ⟨hfin, hsum⟩ := hm
  have hmap : Set.MapsTo (centerPoint X)
      (nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀)
      (nonMonomialLocusGenericPoints X π II ρ₀) :=
    fun z hz => (centerPoint_invariant hU hGC h3 hG hz).1
  have hinj : Set.InjOn (centerPoint X)
      (nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_cases h1 : (1 : K) ∈ C (centerPoint X z₁)
    · have e1 := (centerPoint_eq_of_one_mem hX hG.1 hz₁.1 h1).2.2
      have h1' : (1 : K) ∈ C (centerPoint X z₂) := by
        rw [← heq]
        exact h1
      have e2 := (centerPoint_eq_of_one_mem hX hG.1 hz₂.1 h1').2.2
      exact e1.symm.trans (heq.trans e2)
    · obtain ⟨hcX, hcd₁⟩ := centerPoint_spec (C := C) hz₁.1
      obtain ⟨-, hcd₂⟩ := centerPoint_spec (C := C) hz₂.1
      rw [← heq] at hcd₂
      exact hI K X π II C ρ₀ h3 hG (centerPoint X z₁) hcX (hmap hz₁) h1 z₁ hz₁ z₂ hz₂ hcd₁ hcd₂
  obtain ⟨hfin', hsum', hpos'⟩ := finsum_le_sub_one_of_injOn (centerPoint X) hfin hmap hinj
    (residualOrder π II)
    (residualOrder (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II))
    (fun R => (1 : K) ∉ C R)
    (fun z hz => by
      obtain ⟨-, hA, hB⟩ := centerPoint_invariant hU hGC h3 hG hz
      split_ifs with h1
      · exact (Nat.add_zero _).le.trans (hA h1)
      · exact hB h1)
    (fun R hR h1 => invariant_pos_at_center hGC h3 hG hR h1) hex hsum
  exact ⟨m - 1, by omega, And.intro hfin' hsum'⟩

theorem invariant_drops_after_blowup (hU : HypothesesPreservedByBlowup k) : InvariantDropsAfterBlowup k := by
  exact invariant_drops_after_blowup_of hU (generic_point_characterization k) (generic_point_over_center_unique k)

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
