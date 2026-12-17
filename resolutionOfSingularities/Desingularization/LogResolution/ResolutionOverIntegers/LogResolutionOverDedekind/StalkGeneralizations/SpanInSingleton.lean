import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.ComponentSetting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BlowupChartAxioms.ToricExtensionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.FiberSaturatedLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.RelativeLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogRegularPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncLocusOfRegularParameters
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.RadicalBoundaryEquations

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x z : K} : z ∈ spanIn R {x} ↔ ∃ r ∈ R, z = r * x := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem isUnitIn_of_isUnitIn_mul {O : Subalgebra k K} {a b : K} (ha : a ∈ O) (hb : b ∈ O) (h : IsUnitIn O (a * b)) : IsUnitIn O b := by
  obtain ⟨-, h0, hi⟩ := h
  have ha0 : a ≠ 0 := fun e => h0 (by rw [e, zero_mul])
  have hb0 : b ≠ 0 := fun e => h0 (by rw [e, mul_zero])
  refine ⟨hb, hb0, ?_⟩
  have e : b⁻¹ = a * (a * b)⁻¹ := by field_simp
  rw [e]
  exact O.mul_mem ha hi

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {a b : K} (ha : a ∈ O) (hb : b ∈ nonUnitsIn O) : a * b ∈ nonUnitsIn O :=
  ⟨O.mul_mem ha hb.1, fun h => hb.2 (isUnitIn_of_isUnitIn_mul ha hb.1 h)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.RadicalBoundaryEquations
