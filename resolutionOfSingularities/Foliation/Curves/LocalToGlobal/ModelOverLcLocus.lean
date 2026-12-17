import Foliation.Curves.LocalToGlobal.KummerCoverStateOfData
import Foliation.Curves.GlobalStep.ModelComparisonConclusion
import Foliation.Curves.GlobalStep.PhiAndLocalEquations
import Foliation.Curves.GlobalStep.LcLocusClosed
import Foliation.Curves.LocalToGlobal.InertiaRestrictionSurjectiveProof
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

theorem modelPointEqOnLcLocus : ModelPointEqOnLcLocus.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hXs W hW y hy R₀ hR₀ hdom hlc
  haveI := perfectBaseField_of_charZero' k
  obtain ⟨hXv, -, hZ3, -⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hXv hW
  obtain ⟨J, hJ, hcos, hWJ, -⟩ := hW
  have hopen : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hXv hR⟩
  have hR₀W : R₀ ∈ W := by
    rw [hWJ]
    have h1 : (1 : K) ∈ nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀ := by
      by_contra h; exact ((hZ3 R₀ hR₀).2 h) hlc
    obtain ⟨-, n, hn⟩ := hcos R₀ hR₀ h1
    rw [one_pow] at hn
    obtain ⟨hJO, hsp, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hopen hJ hR₀
    have h1J : (1 : K) ∈ J R₀ := by rw [← hsp]; exact hn
    refine ((ChartProperties.normalizedBlowupChartDescription k).of_princ hXv hJ hR₀).2 ⟨1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hxO : x ∈ R₀ := hJO hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x, hxO⟩, by simp [Subalgebra.smul_def]⟩
    · rw [← hsp]; exact Submodule.span_mono (Set.singleton_subset_iff.2 h1J)
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hy
  have hloc : IsLocalSubalgebra y := ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1
  obtain ⟨V, hV, hVd⟩ := (ChartProperties.subalgebraSpectrumProperties k).val_ex hloc
  exact hWv.2 y hy R₀ hR₀W V hV hVd (Localizations.dominates_trans hVd hdom)

theorem existsPostGluingState_of_vgDataAtStableUnderUnitMultiples (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) : ExistsPostGluingState.{u} :=
  existsPostGluingState_of_unitStability_and_ramification hVU modelPointEqOnLcLocus inertiaRestrictionSurjective essEtaleOverReducedIsReduced
    Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField

end Foliation.Curves.LocalToGlobal
