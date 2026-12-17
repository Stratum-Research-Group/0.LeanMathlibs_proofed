import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableModelGoodNearStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereTopology
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogRegularOfSnc

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem boundaryIdealWithDivisors_fin_zero (π : IdealSheaf k K) (R : Subalgebra k K) (S : Set K) (hπ : π R = spanIn R S) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (fun i : Fin 0 => i.elim0) R = π R := by
  have hI : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (fun i : Fin 0 => i.elim0) R = (R : Set K) := by
    ext f; simp [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal]
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
  rw [hI, hπ]
  unfold spanIn
  apply Set.Subset.antisymm
  · refine fun x hx => (Submodule.span_le.2 ?_ : _ ≤ Submodule.span R S) hx
    rintro f ⟨a, ha, b, hb, rfl⟩
    have := (Submodule.span R S).smul_mem (⟨b, hb⟩ : R) ha
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rw [mul_comm]; exact this
  · intro x hx
    apply Submodule.subset_span
    exact ⟨x, hx, 1, R.one_mem, (mul_one x).symm⟩

theorem isLogRegular_of_isSncWithDivisors (π : IdealSheaf k K) (R : Subalgebra k K) (S : Set K) (hπ : π R = spanIn R S)
    (h : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π (fun i : Fin 0 => i.elim0) R) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular π R := by
  obtain ⟨⟨C, -⟩, -⟩ := h
  rw [boundaryIdealWithDivisors_fin_zero π R S hπ] at C
  exact ⟨C⟩

theorem radicalIn_spanIn_singleton (R : Subalgebra k K) (g : K) : radicalIn R (spanIn R {g}) = radicalIn R {g} := by
  unfold radicalIn
  rw [show spanIn R (spanIn R {g}) = spanIn R {g} by unfold spanIn; rw [Submodule.span_eq]]

theorem exp_neg_one_lt_one : Real.exp (-1) < 1 := by
  have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
  rwa [Real.exp_zero] at this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogRegularOfSnc
