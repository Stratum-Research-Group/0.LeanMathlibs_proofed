import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormSphereSublevel

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealNorm_unitIdeal_of_mem_normSphere {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) : idealNorm F.X unitIdeal w = 1 := by
  obtain ⟨R, hR, hc⟩ := hw.1.2.2
  apply IsGreatest.csSup_eq
  refine ⟨⟨R, hR, hc, 1, R.one_mem, w.one.symm⟩, ?_⟩
  rintro t ⟨R', _, hc', f, hf, rfl⟩
  exact (hc'.2 f hf).1

theorem sublevelSet_unitIdeal_eq_empty_of_lt_one {j : ℕ} (F : EquivariantBoundaryVariety k K j) {x : ℝ} (hx : x < 1) :
    sublevelSet F unitIdeal unitIdeal x = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hw, hle⟩
  rw [idealNorm_unitIdeal_of_mem_normSphere F hw, mul_one] at hle
  linarith

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormSphereSublevel

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormSphereSublevel

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsPrincipalLogResolutionOfExtending : ExistsPrincipalLogResolutionOfExtending.{u} p := by
  intro hS K _ _ _ F hF m D hD hDs l I hI
  have hq : F.IsAdmissibleIdeal F.X (unitIdeal : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitIdealEquivariance.isAdmissibleIdeal_unitIdeal F
  have hlev : sublevelSet F unitIdeal unitIdeal (Real.exp (-((1 : ℚ) : ℝ))) = ∅ := by
    apply sublevelSet_unitIdeal_eq_empty_of_lt_one
    rw [Rat.cast_one]
    exact Real.exp_zero ▸ Real.exp_lt_exp.mpr (by norm_num)
  have hstr : IsSncStructureNear F D (sublevelSet F unitIdeal unitIdeal (Real.exp (-((1 : ℚ) : ℝ)))) (normalizedBlowup F.X unitIdeal) ∅ := by
    refine ⟨⟨unitIdeal, hq, rfl⟩, ⟨Set.empty_subset _, fun R hR => hR.elim⟩, fun R hR => hR.elim,
      fun R hR => hR.elim, ?_⟩
    rw [hlev]
    exact ⟨Set.empty_subset _, ∅, @isOpen_empty _ F.topology, Set.empty_subset _, by simp⟩
  obtain ⟨J, hJ, _⟩ := hS m K F hF D hD hDs unitIdeal unitIdeal hq hq 1 2 (by norm_num) (by norm_num)
    (normalizedBlowup F.X unitIdeal) ∅ hstr (fun R hR => hR.elim) l I hI (fun _ R hR => hR.elim)
  exact ⟨J, hJ⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
