import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Mathlib.RingTheory.MvPowerSeries.Substitution
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

namespace RescaledSubstitution

variable {R : Type*} [CommRing R]

noncomputable def rescaledSubst (nB l : ℕ) (c : R) : Fin nB → MvPowerSeries (Fin (nB + l)) R :=
  fun i => MvPowerSeries.C c * MvPowerSeries.X (Fin.castAdd l i)

theorem hasSubst_rescaledSubst (nB l : ℕ) (c : R) : MvPowerSeries.HasSubst (rescaledSubst nB l c) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun i => by simp [rescaledSubst])

noncomputable def rescaleEmbedding (nB l : ℕ) (c : R) : MvPowerSeries (Fin nB) R →ₐ[R] MvPowerSeries (Fin (nB + l)) R :=
  MvPowerSeries.substAlgHom (R := R) (S := R) (hasSubst_rescaledSubst nB l c)

theorem rescaleEmbedding_C (nB l : ℕ) (c r : R) : rescaleEmbedding nB l c (MvPowerSeries.C r) = MvPowerSeries.C r := by
  have h := (rescaleEmbedding nB l c).commutes r
  simpa [MvPowerSeries.algebraMap_apply] using h

theorem rescaleEmbedding_X (nB l : ℕ) (c : R) (i : Fin nB) :
    rescaleEmbedding nB l c (MvPowerSeries.X i) = MvPowerSeries.C c * MvPowerSeries.X (Fin.castAdd l i) := by
  simp only [rescaleEmbedding, MvPowerSeries.substAlgHom_X, rescaledSubst]

theorem constantCoeff_rescaleEmbedding (nB l : ℕ) (c : R) (f : MvPowerSeries (Fin nB) R) :
    MvPowerSeries.constantCoeff (rescaleEmbedding nB l c f) = MvPowerSeries.constantCoeff f := by
  have hf : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
      (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by ring
  have h0 : MvPowerSeries.constantCoeff (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) = 0 := by
    simp
  have h1 : MvPowerSeries.constantCoeff
      (rescaleEmbedding nB l c (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f))) = 0 := by
    simp only [rescaleEmbedding, MvPowerSeries.coe_substAlgHom]
    exact MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_rescaledSubst nB l c) (fun i => by simp [rescaledSubst]) h0
  conv_lhs => rw [hf]
  rw [map_add, map_add, rescaleEmbedding_C, h1]
  simp

end RescaledSubstitution

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
