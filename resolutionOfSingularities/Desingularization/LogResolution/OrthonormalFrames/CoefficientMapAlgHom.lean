import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientMaps
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k P Q F : Type u} [Field k] [NormedField P] [Algebra k P] [NormedField Q] [Algebra k Q]
  [Field F] [Algebra k F] {σ : Type}

noncomputable def mapCoeffAlgHom (i : P →ₐ[k] Q) (Φ : F →ₐ[k] MvPowerSeries σ P) : F →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp Φ.toRingHom with
    commutes' := fun c => by
      show MvPowerSeries.map (i : P →+* Q) (Φ (algebraMap k F c)) = _
      rw [Φ.commutes]
      ext I
      simp [MvPowerSeries.algebraMap_apply] }

theorem mapCoeffAlgHom_apply (i : P →ₐ[k] Q) (Φ : F →ₐ[k] MvPowerSeries σ P) (h : F) :
    mapCoeffAlgHom i Φ h = MvPowerSeries.map (i : P →+* Q) (Φ h) := rfl

theorem isVirtualCoordinates_mapCoeffAlgHom (p : ℕ) (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (η : F →ₐ[k] P)
    (Φ : F →ₐ[k] MvPowerSeries σ P) (h : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (i.comp η) (mapCoeffAlgHom i Φ) where
  const h' := by
    rw [mapCoeffAlgHom_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h.const]; rfl
  contr h' I := by
    rw [mapCoeffAlgHom_apply, MvPowerSeries.coeff_map]
    simp only [AlgHom.coe_comp, Function.comp_apply]
    rw [RingHom.coe_coe, hi, hi]; exact h.contr h' I
  gen N m c hc := by
    obtain ⟨r, hh, a, ha, he⟩ := h.gen N m c hc
    refine ⟨r, hh, fun s => i (a s), fun s => ?_, fun I hI => ?_⟩
    · simp only [AlgHom.coe_comp, Function.comp_apply, hi]; exact ha s
    · classical
      have := he I hI
      have e1 : coeff I (∑ s, i (a s) • mapCoeffAlgHom i Φ (hh s)) = i (coeff I (∑ s, a s • Φ (hh s))) := by
        simp [map_sum, mapCoeffAlgHom_apply, MvPowerSeries.coeff_map]
      rw [e1, this, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      split_ifs <;> simp

theorem varsSubset_map (i : P →+* Q) (S : Set σ) (f : MvPowerSeries σ P) (h : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (MvPowerSeries.map i f) := by
  intro I hI m hm
  refine h I ?_ m hm
  intro h0
  apply hI
  rw [MvPowerSeries.coeff_map, h0, map_zero]

theorem restrictToFiber_map {n j : ℕ} (i : P →+* Q) (f : MvPowerSeries (Fin n) P) :
    restrictToFiber (j := j) (MvPowerSeries.map i f) = MvPowerSeries.map i (restrictToFiber (j := j) f) := by
  ext I
  rw [MvPowerSeries.coeff_map]
  rfl

end
end Desingularization.LogResolution.DeckTransformations.CoefficientMaps
