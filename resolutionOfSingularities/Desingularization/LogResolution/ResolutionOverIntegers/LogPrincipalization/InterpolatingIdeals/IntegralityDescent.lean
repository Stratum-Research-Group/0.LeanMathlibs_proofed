import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace
open Polynomial
universe u

theorem exists_algebraMap_eq_of_isIntegral {K K₂ : Type u} [Field K] [Field K₂] [Algebra K K₂] {T : K₂}
    (hT : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤) {y : K₂} (hy : IsIntegral K y) :
    ∃ z : K, algebraMap K K₂ z = y := by
  by_contra hne
  push Not at hne
  have hyT : y ∈ IntermediateField.adjoin K {T} := by rw [hadj]; exact IntermediateField.mem_top
  obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_simple_iff K y).1 hyT
  by_cases hg0 : aeval T g = 0
  · rw [hg0, div_zero] at hfg
    exact hne 0 (by rw [map_zero, hfg])
  set E := IntermediateField.adjoin K {y} with hE
  have hyE : y ∈ E := IntermediateField.mem_adjoin_simple_self K y
  let e : E := ⟨y, hyE⟩
  let P : E[X] := f.map (algebraMap K E) - C e * g.map (algebraMap K E)
  have hPT : aeval T P = 0 := by
    simp only [P, map_sub, map_mul, aeval_C, aeval_map_algebraMap]
    show aeval T f - y * aeval T g = 0
    rw [hfg, div_mul_cancel₀ _ hg0, sub_self]
  have hP0 : P ≠ 0 := by
    intro hP
    have hg : g ≠ 0 := by rintro rfl; exact hg0 (by simp)
    obtain ⟨i, hi⟩ : ∃ i, g.coeff i ≠ 0 := by
      by_contra h; push Not at h; exact hg (Polynomial.ext (by simpa using h))
    have hc := congrArg (fun Q : E[X] => ((Q.coeff i : E) : K₂)) hP
    simp only [P, coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at hc
    have hc' : algebraMap K K₂ (f.coeff i) - y * algebraMap K K₂ (g.coeff i) = 0 := by
      have := hc
      simpa using this
    apply hne (f.coeff i / g.coeff i)
    have hgi : algebraMap K K₂ (g.coeff i) ≠ 0 := (_root_.map_ne_zero _).2 hi
    rw [map_div₀, div_eq_iff hgi]
    exact (sub_eq_zero.1 hc')
  have halgE : IsAlgebraic E T := ⟨P, hP0, hPT⟩
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple hy
  exact hT (halgE.restrictScalars K)

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace
