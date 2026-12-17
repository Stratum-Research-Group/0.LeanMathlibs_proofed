import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenLocusAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms

theorem eq_of_log_div_eq {x y : ℝ} {D : ℕ} (hx : 0 < x) (hy : 0 < y) (hD : 1 ≤ D)
    (h : Real.log x / D = Real.log y / D) : x = y := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD' : (D : ℝ) ≠ 0 := by linarith
  have hlog : Real.log x = Real.log y := (div_left_inj' hD').1 h
  exact Real.log_injOn_pos hx hy hlog

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
