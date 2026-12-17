import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryMonomialLifts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentRestrictionSnc
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

structure TraceLocalData (h : ComponentSetting p K) where
  R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  hRW : R ∈ h.Wa
  hRO : R ≤ h.O
  C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D R)
  hS : IsPositiveOrthant C
  i : Fin C.r
  hiff : ∀ z ∈ R, z ∈ nonUnitsIn h.O ↔ z ∈ spanIn R {C.boundaryEquation i}
  hcen : ∀ t ∈ h.O, ∃ s ∈ R, IsUnitIn h.O s ∧ s * t ∈ R
  hsub : ∀ j, {O' | O' ∈ h.D j ∧ R ≤ O'}.Subsingleton
  g : K
  hg : pullback h.F.X h.F.π R = spanIn R {g}

namespace TraceLocalData
variable {h : ComponentSetting p K} (d : TraceLocalData h) [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

abbrev residuePoint : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH := residueSubalgebra h.O h.ρ d.R

theorem boundaryEquation_mem (l : Fin d.C.r) : d.C.boundaryEquation l ∈ d.R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem d.C d.hS l

theorem parameters_mem (j : Fin d.C.c) : d.C.y j ∈ d.R := d.C.yR j

theorem boundaryGenerator_mem_point : d.g ∈ d.R := MonomialBlowupCenter.pullback_boundaryIdeal_subset h.F d.R (by rw [d.hg]; exact Submodule.subset_span rfl)

theorem boundaryGenerator_mem_component : d.g ∈ h.O := d.hRO d.boundaryGenerator_mem_point

noncomputable def residueBoundaryGenerator : h.KH := h.ρ ⟨d.g, d.boundaryGenerator_mem_component⟩

noncomputable def residueBoundaryEquation (l : Fin d.C.r) : h.KH := h.ρ ⟨d.C.boundaryEquation l, d.hRO (d.boundaryEquation_mem l)⟩

noncomputable def residueParameter (j : Fin d.C.c) : h.KH := h.ρ ⟨d.C.y j, d.hRO (d.parameters_mem j)⟩

noncomputable def otherIndexEquiv : Fin (d.C.r - 1) ≃ {l : Fin d.C.r // l ≠ d.i} :=
  (Fintype.equivFinOfCardEq (card_ne_eq_sub_one d.i)).symm

noncomputable def residueOtherBoundaryEquation (k : Fin (d.C.r - 1)) : h.KH := d.residueBoundaryEquation (d.otherIndexEquiv k)

theorem residueBoundaryEquation_mem (l : Fin d.C.r) : d.residueBoundaryEquation l ∈ d.residuePoint := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift.apply_mem_residueSubalgebra d.hRO (d.boundaryEquation_mem l)

theorem residueParameter_mem (j : Fin d.C.c) : d.residueParameter j ∈ d.residuePoint := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift.apply_mem_residueSubalgebra d.hRO (d.parameters_mem j)

def tracePrime (O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Ideal d.residuePoint :=
  Ideal.span {z : d.residuePoint | ∃ x : h.O, (x : K) ∈ d.R ∧ (x : K) ∈ nonUnitsIn O' ∧ h.ρ x = z}

end TraceLocalData

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem exists_traceLocalData {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRW : R ∈ h.Wa) (hRO : R ≤ h.O)
    (hsnc : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D R) {g : K} (hg : pullback h.F.X h.F.π R = spanIn R {g}) :
    ∃ d : TraceLocalData h, d.R = R ∧ d.g = g := by
  obtain ⟨C, hS⟩ := hsnc.1
  obtain ⟨hOW, hvalO, hnO⟩ := mem_modelSpace_of_mem_divisors h h.hO
  have := hnO
  have hps := MonomialBlowupCenter.pullback_boundaryIdeal_subset h.F R
  obtain ⟨i, -, hiff, hcen⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hRW C hS hOW hvalO hRO (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hRO hvalO h.hO hps)
  exact ⟨⟨R, hRW, hRO, C, hS, i, hiff, hcen, hsnc.2, g, hg⟩, rfl, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

end
