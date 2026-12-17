import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LocalizationToPowerSeries

open MvPowerSeries

theorem exists_localization_ringHom_mvPowerSeries (E W : Type u) [CommRing E] [CommRing W] (n : ℕ) (u : E →+* W)
    (Ψ : E →+* MvPowerSeries (Fin n) E)
    (ut : Localization ((IsUnit.submonoid W).comap u) →+* W)
    (hut : ut.comp (algebraMap _ _) = u)
    (hΨ : ∀ e, MvPowerSeries.constantCoeff (Ψ e) = e) :
    ∃ Ψ' : Localization ((IsUnit.submonoid W).comap u) →+*
        MvPowerSeries (Fin n) (Localization ((IsUnit.submonoid W).comap u)),
      (∀ e, Ψ' (algebraMap _ _ e) = MvPowerSeries.map (algebraMap _ _) (Ψ e)) ∧
      ∀ D : W →+* MvPowerSeries (Fin n) W, (∀ e, D (u e) = MvPowerSeries.map u (Ψ e)) →
        ∀ e', D (ut e') = MvPowerSeries.map ut (Ψ' e') := by
  let S := (IsUnit.submonoid W).comap u
  let φ : E →+* MvPowerSeries (Fin n) (Localization S) :=
    (MvPowerSeries.map (algebraMap E (Localization S))).comp Ψ
  have hφ : ∀ s : S, IsUnit (φ s) := by
    intro s
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hc : MvPowerSeries.constantCoeff (φ s) = algebraMap E (Localization S) s := by
      simp only [φ, RingHom.comp_apply, MvPowerSeries.constantCoeff_map, hΨ]
    rw [hc]
    exact IsLocalization.map_units (Localization S) s
  refine ⟨IsLocalization.lift hφ, fun e => ?_, fun D hD => ?_⟩
  · rw [IsLocalization.lift_eq]
    rfl
  · have key : D.comp ut = (MvPowerSeries.map ut).comp (IsLocalization.lift hφ) := by
      apply IsLocalization.ringHom_ext S
      ext e : 1
      simp only [RingHom.comp_apply, IsLocalization.lift_eq, φ]
      have h1 : ut (algebraMap E _ e) = u e := RingHom.congr_fun hut e
      have h2 : (MvPowerSeries.map (σ := Fin n) ut).comp (MvPowerSeries.map (algebraMap E _)) =
          MvPowerSeries.map u := by
        rw [← MvPowerSeries.map_comp, hut]
      rw [h1, hD, ← h2]
      rfl
    intro e'
    exact RingHom.congr_fun key e'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LocalizationToPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem exists_mvPowerSeries_ringHom_localization : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.PowerSeriesMapExtendsToLocalization.{u} := by
  intro E W _ _ n u Ψ ut hut hΨ
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LocalizationToPowerSeries.exists_localization_ringHom_mvPowerSeries E W n u Ψ ut hut hΨ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
