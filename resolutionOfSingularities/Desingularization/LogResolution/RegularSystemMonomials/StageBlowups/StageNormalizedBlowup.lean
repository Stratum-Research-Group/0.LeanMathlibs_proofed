import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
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
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace StageBlowups
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact (hB.spec_iff.mp hRA).1

theorem isOpenSubspace_self (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  unfold LogRegularModels.IsOpenSubspace
  exact ⟨subset_rfl, fun R hR => hV.pt hW hR⟩

theorem eq_spanIn_one_of_one_mem {R : Subalgebra k K} {J : Set K} (hsub : J ⊆ R) (hspan : _root_.Desingularization.LogRegularModels.spanIn R J = J)
    (h1 : (1 : K) ∈ J) : J = _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  have hsup : ∀ x ∈ LogRegularModels.spanIn R ({1} : Set K), x ∈ J := by
    intro x hx
    have h2 : x ∈ LogRegularModels.spanIn R J :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr h1) hx
    rwa [hspan] at h2
  ext x
  constructor
  · intro hx
    have hxR : x ∈ R := hsub hx
    show x ∈ (Submodule.span R ({1} : Set K) : Set K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hxR⟩, by simp [Subalgebra.smul_def]⟩
  · exact hsup x

theorem one_mem_of_one_mem_spanIn_of_dominates {R R' : Subalgebra k K} (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hR' : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) {J : Set K}
    (hsub : J ⊆ R) (hspan : _root_.Desingularization.LogRegularModels.spanIn R J = J) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R' J) : (1 : K) ∈ J := by
  by_contra hne
  have hJnon : J ⊆ LogRegularModels.nonUnits R := by
    intro x hx
    show x ∈ R ∧ ¬ LogRegularModels.IsUnitIn R x
    refine ⟨hsub hx, ?_⟩
    rintro ⟨-, hx0, hxinv⟩
    apply hne
    have hmul : x⁻¹ * x ∈ LogRegularModels.spanIn R J := by
      show x⁻¹ * x ∈ (Submodule.span R J : Set K)
      have hs := Submodule.smul_mem (Submodule.span R J) (⟨x⁻¹, hxinv⟩ : R) (Submodule.subset_span hx)
      simpa [Subalgebra.smul_def] using hs
    rw [hspan, inv_mul_cancel₀ hx0] at hmul
    exact hmul
  have hsub' : J ⊆ LogRegularModels.nonUnits R' := hJnon.trans hd.2
  have hin : (1 : K) ∈ LogRegularModels.spanIn R' (LogRegularModels.nonUnits R') := Submodule.span_mono hsub' h1
  rw [hB.nonU_add hR'] at hin
  obtain ⟨-, hu⟩ := hin
  exact hu ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩

end StageBlowups

private theorem spanIn_spanIn_singleton_of_le {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R R' : Subalgebra k K} (h : R ≤ R') (g : K) :
    LogRegularModels.spanIn R' (LogRegularModels.spanIn R {g}) = LogRegularModels.spanIn R' {g} := by
  apply Set.Subset.antisymm
  · show ((Submodule.span R' (LogRegularModels.spanIn R {g})) : Set K) ⊆ (Submodule.span R' ({g} : Set K) : Set K)
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.mem_span_singleton.mpr ⟨⟨a, h a.2⟩, by simp [Subalgebra.smul_def]⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Submodule.subset_span (Set.mem_singleton g)))

private theorem transverseCut_congr {k K : Type u} [Field k] [Field K] [Algebra k K]
    {π π' : LogRegularModels.IdealSheaf k K} {ξ R : Subalgebra k K} {c : ℕ} (e : π R = π' R)
    (h : IsTransverseCut π ξ R c) : IsTransverseCut π' ξ R c := by
  unfold IsTransverseCut at h ⊢
  rw [← e]
  exact h

open StageBlowups in
theorem stageNormalizedBlowup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.StageNormalizedBlowup k := by
  intro K _ _ X π J hX hπ hgood hJ hπJ
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k
  have hD := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hC := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hB
    (Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hB) hV
  obtain ⟨hX', hPB, -, -⟩ := hD.var hX hJ
  have hOver : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (LogRegularModels.normalizedBlowup X J) X := hPB.1
  have hOO := isOpenSubspace_self hV hX'
  have hloc : ∀ R' ∈ LogRegularModels.normalizedBlowup X J, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' :=
    fun R' h => isLocalSubalgebra_of_mem hB hV hX' h
  have hloc0 : ∀ R ∈ X, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := fun R h => isLocalSubalgebra_of_mem hB hV hX h
  have hself : ∀ R ∈ X, LogRegularModels.pullback X π R = π R := fun R h => hC.pull_self hX hπ h
  have hat : ∀ R ∈ X, π R ⊆ R ∧ LogRegularModels.spanIn R (π R) = π R := fun R h =>
    let t := hC.at_pt (isOpenSubspace_self hV hX) hπ h
    ⟨t.1, t.2.1⟩
  have hmem : ∀ R ∈ X, 1 ∈ J R → R ∈ LogRegularModels.normalizedBlowup X J := by
    intro R hR h1
    have hpt : ∀ S ∈ ({R} : Set (Subalgebra k K)), Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S := by
      rintro S rfl
      obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
      exact ⟨A, hA, hRA⟩
    have hov : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver ({R} : Set (Subalgebra k K)) X := by
      rintro S rfl
      exact ⟨S, hR, le_rfl, subset_rfl⟩
    have hpr : ∀ S ∈ ({R} : Set (Subalgebra k K)),
        Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (LogRegularModels.pullback X J) S := by
      rintro S rfl
      refine ⟨1, ?_⟩
      rw [hC.pull_self hX hJ hR]
      have t := hC.at_pt (isOpenSubspace_self hV hX) hJ hR
      exact eq_spanIn_one_of_one_mem t.1 t.2.1 h1
    obtain ⟨R'', hR'', hd⟩ := (hN.over_iff hX hJ hpt hov).mp hpr R rfl
    obtain ⟨R0, hR0, hd0⟩ := hOver R'' hR''
    have hdR0 : LogRegularModels.Dominates R R0 := ⟨hd0.1.trans hd.1, hd0.2.trans hd.2⟩
    have hRR0 : R = R0 := hV.dom_eq hX hR hR0 (hloc0 R hR) ⟨le_rfl, subset_rfl⟩ hdR0
    subst hRR0
    have hR''R : R'' = R := le_antisymm hd.1 hd0.1
    rwa [hR''R] at hR''
  have hcollapse : ∀ R ∈ X, 1 ∈ J R → ∀ R' ∈ LogRegularModels.normalizedBlowup X J, LogRegularModels.Dominates R' R → R' = R := by
    intro R hR h1 R' hR' hd
    exact (hV.dom_eq hX' (hmem R hR h1) hR' (hloc R' hR') hd ⟨le_rfl, subset_rfl⟩).symm
  have hone : ∀ R' ∈ LogRegularModels.normalizedBlowup X J, 1 ∈ LogRegularModels.pullback X π R' → R' ∈ X ∧ 1 ∈ π R' := by
    intro R' hR' h1
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    rw [hC.pull_at hX hR (hloc R' hR') hd] at h1
    have h1R : (1 : K) ∈ π R :=
      one_mem_of_one_mem_spanIn_of_dominates hB (hloc R' hR') hd (hat R hR).1 (hat R hR).2 h1
    have hRR : R' = R := hcollapse R hR (hπJ R hR h1R) R' hR' hd
    subst hRR
    exact ⟨hR, h1R⟩
  refine ⟨?_, ?_, ?_, hone, ?_, ?_, ?_⟩
  · intro hprin
    refine ⟨hX', (hC.pull_idl hX hOO hOver hπ).1, hprin, ?_⟩
    intro R' hR' h1
    obtain ⟨hRX, h1R⟩ := hone R' hR' h1
    have hlr := hgood R' hRX h1R
    unfold LogRegularModels.IsLogRegular at hlr ⊢
    rw [hself R' hRX]
    exact hlr
  · intro hprin R' hR'
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    obtain ⟨g, hg⟩ := hprin R hR
    refine ⟨g, ?_⟩
    rw [hC.pull_at hX hR (hloc R' hR') hd, hg]
    exact spanIn_spanIn_singleton_of_le hd.1 g
  · intro R hR h1
    exact ⟨hmem R hR h1, hself R hR, hcollapse R hR h1⟩
  · rintro ξ c ⟨hξ, h1, hcut⟩
    refine ⟨hmem ξ hξ (hπJ ξ hξ h1), by rw [hself ξ hξ]; exact h1, ?_⟩
    intro R hR hle h1R
    obtain ⟨hRX, h1R'⟩ := hone R hR h1R
    exact transverseCut_congr (hself R hRX).symm (hcut R hRX hle h1R')
  · intro h ξ hsep R' hR' i j hi hj
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    exact hsep R hR i j (hd.1.trans hi) (hd.1.trans hj)
  · intro T hT hex
    exact hC.pull_pull hX hX' hOver hT hex

end Desingularization.LogResolution.RegularSystemMonomials
