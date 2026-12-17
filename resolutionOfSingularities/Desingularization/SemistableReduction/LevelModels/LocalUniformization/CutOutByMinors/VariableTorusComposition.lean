import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.VariableTorusDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
universe u

section
variable {k K K' K'' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem isDeformationMap_and_preservesCoordinates_of_torus_zero (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {s : ℕ} {i : K →ₐ[k] K'} {u : K'} (hVu : IsPurelyTranscendentalBy i ![u]) {i' : K' →ₐ[k] K''}
    {v : Fin s → K''} (hV : IsPurelyTranscendentalBy i' v) {τu : PowerSeriesHom vk K' (Fin 1)} (hm : IsDeformationMap τu) (h1 : ∀ f, τu (i f) = C (i f))
    (h2 : τu u = C u * (1 + X 0)) {τ' : PowerSeriesHom vk K'' Unit} (hT : IsVariableTorus (i'.comp i) (Fin.cons (i' u) v) 0 τ') :
    IsDeformationMap τ' ∧ ∀ {η : SeminormPoint vk K''} (C : FramedSemistableRing η), (∀ τ'' : PowerSeriesHom vk K'' (Fin 1), IsExtensionFixing i' v τu τ'' → C.PreservesCoordinates τ'') →
      C.PreservesCoordinates τ' := by
  let e : Fin 1 ≃ Unit := Equiv.ofUnique (Fin 1) Unit
  let τ'' : PowerSeriesHom vk K'' (Fin 1) := ((renameEquiv K'' e.symm).toAlgHom.restrictScalars k).comp τ'
  have hτ : ∀ f, τ'' f = rename e.symm (τ' f) := fun f => rfl
  have hback : ∀ f, τ' f = renameEquiv K'' e (τ'' f) := fun f =>
    ((renameEquiv K'' e).apply_symm_apply (τ' f)).symm
  have hu : τ' (i' u) = C (i' u) * (1 + X ()) := by
    have := hT.2 0
    simpa using this
  have hvb : ∀ b, τ' (v b) = C (v b) := fun b => by
    have := hT.2 b.succ
    simpa [Fin.succ_ne_zero] using this
  have : IsDomain (MvPowerSeries (Fin 1) K'') := NoZeroDivisors.to_isDomain _
  have key : (mapAlgHom (σ := Fin 1) i').comp τu = τ''.comp i' := by
    refine algHom_ext_of_isPurelyTranscendentalBy_single hPowerSeriesExtensionProperties hVu _ _ (fun g => ?_) ?_
    · simp only [AlgHom.comp_apply, mapAlgHom_apply, h1, map_C, hτ]
      rw [show i' (i g) = (i'.comp i) g from rfl, hT.1 g, rename_C]
      rfl
    · simp only [AlgHom.comp_apply, mapAlgHom_apply, h2, map_mul, map_C, map_add, map_one, map_X, hτ, hu,
        rename_C, rename_X]
      have : e.symm () = 0 := Subsingleton.elim _ _
      rw [this]
      rfl
  have hE : IsExtensionFixing i' v τu τ'' := by
    refine ⟨fun f d => ?_, fun b => by rw [hτ, hvb, rename_C]⟩
    have := congrArg (coeff d) (DFunLike.congr_fun key f)
    simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at this
    exact this.symm
  refine ⟨isDeformationMap_of_constantCoeff_eq hPowerSeriesExtensionProperties hV τ' (fun f => ?_) (fun b => by rw [hvb, constantCoeff_C]), fun C hC => ?_⟩
  · rw [hback, renameEquiv_eq_rename, constantCoeff_rename]
    exact isDeformationMap_of_isExtensionFixing hPowerSeriesExtensionProperties hV hm hE (i' f)
  · exact preservesCoordinates_rename e C hback (hC τ'' hE)

theorem isVariableTorus_of_comp_succ (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {s : ℕ} {i : K →ₐ[k] K'} {u : K'} (hVu : IsPurelyTranscendentalBy i ![u]) {i' : K' →ₐ[k] K''}
    {v : Fin s → K''} {b : Fin s} {τ' : PowerSeriesHom vk K'' Unit} (hT : IsVariableTorus (i'.comp i) (Fin.cons (i' u) v) b.succ τ') :
    IsVariableTorus i' v b τ' := by
  have : IsDomain (MvPowerSeries Unit K'') := NoZeroDivisors.to_isDomain _
  refine ⟨fun f => ?_, fun b' => ?_⟩
  · have key : τ'.comp i' = (IsScalarTower.toAlgHom k K'' (MvPowerSeries Unit K'')).comp i' := by
      refine algHom_ext_of_isPurelyTranscendentalBy_single hPowerSeriesExtensionProperties hVu _ _ (fun g => ?_) ?_
      · simp only [AlgHom.comp_apply]
        rw [show i' (i g) = (i'.comp i) g from rfl, hT.1 g]
        rw [IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      · have := hT.2 0
        simp only [Fin.cons_zero, (Fin.succ_ne_zero b).symm, if_false] at this
        simp only [AlgHom.comp_apply, this]
        rw [IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have := DFunLike.congr_fun key f
    simp only [AlgHom.comp_apply] at this
    rw [IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this
  · have := hT.2 b'.succ
    simpa [Fin.succ_inj] using this

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
