import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {R : Type u} [CommRing R] {l : ℕ}

noncomputable def oneAddXUnit (R : Type u) [CommRing R] {l : ℕ} (i : Fin l) : (MvPowerSeries (Fin l) R)ˣ :=
  have h : MvPowerSeries.constantCoeff (1 + MvPowerSeries.X i : MvPowerSeries (Fin l) R) = ((1 : Rˣ) : R) := by
    rw [map_add, map_one, MvPowerSeries.constantCoeff_X, add_zero, Units.val_one]
  ⟨1 + MvPowerSeries.X i, MvPowerSeries.invOfUnit _ 1, MvPowerSeries.mul_invOfUnit _ _ h,
    MvPowerSeries.invOfUnit_mul _ _ h⟩

theorem coe_oneAddXUnit (i : Fin l) : ((oneAddXUnit R i : (MvPowerSeries (Fin l) R)ˣ) : MvPowerSeries (Fin l) R) = 1 + MvPowerSeries.X i := rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
