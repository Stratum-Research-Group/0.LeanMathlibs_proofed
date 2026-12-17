import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BaseChange
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {k P Q F : Type u} [Field k] [NormedField P] [Algebra k P] [NormedField Q] [Algebra k Q]
  [Field F] [Algebra k F] {σ : Type}

noncomputable def baseChangeMap (i : P →ₐ[k] Q) (Φ : F →ₐ[k] MvPowerSeries σ P) : F →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp Φ.toRingHom with
    commutes' := fun c => by
      show MvPowerSeries.map (i : P →+* Q) (Φ (algebraMap k F c)) = _
      rw [Φ.commutes]
      ext I
      simp [MvPowerSeries.algebraMap_apply] }

theorem mapAlgHom_apply (i : P →ₐ[k] Q) (Φ : F →ₐ[k] MvPowerSeries σ P) (h : F) :
    baseChangeMap i Φ h = MvPowerSeries.map (i : P →+* Q) (Φ h) := rfl

theorem valuationCondition_map (p : ℕ) (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (η : F →ₐ[k] P)
    (Φ : F →ₐ[k] MvPowerSeries σ P) (h : IsValuationCompatible p η Φ) : IsValuationCompatible p (i.comp η) (baseChangeMap i Φ) where
  const h' := by
    rw [mapAlgHom_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h.const]; rfl
  contr h' I := by
    rw [mapAlgHom_apply, MvPowerSeries.coeff_map]
    simp only [AlgHom.coe_comp, Function.comp_apply]
    rw [RingHom.coe_coe, hi, hi]; exact h.contr h' I
  gen N m c hc := by
    obtain ⟨r, hh, a, ha, he⟩ := h.gen N m c hc
    refine ⟨r, hh, fun s => i (a s), fun s => ?_, fun I hI => ?_⟩
    · simp only [AlgHom.coe_comp, Function.comp_apply, hi]; exact ha s
    · classical
      have := he I hI
      have e1 : coeff I (∑ s, i (a s) • baseChangeMap i Φ (hh s)) = i (coeff I (∑ s, a s • Φ (hh s))) := by
        simp [map_sum, mapAlgHom_apply, MvPowerSeries.coeff_map]
      rw [e1, this, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      split_ifs <;> simp

theorem mem_variables_map (i : P →+* Q) (S : Set σ) (f : MvPowerSeries σ P) (h : SupportedIn S f) :
    SupportedIn S (MvPowerSeries.map i f) := by
  intro I hI m hm
  refine h I ?_ m hm
  intro h0; apply hI; rw [MvPowerSeries.coeff_map, h0, map_zero]

theorem fiber_map {n j : ℕ} (i : P →+* Q) (f : MvPowerSeries (Fin n) P) :
    fiber (j := j) (MvPowerSeries.map i f) = MvPowerSeries.map i (fiber (j := j) f) := by
  ext I; rw [MvPowerSeries.coeff_map]; rfl

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BaseChange
