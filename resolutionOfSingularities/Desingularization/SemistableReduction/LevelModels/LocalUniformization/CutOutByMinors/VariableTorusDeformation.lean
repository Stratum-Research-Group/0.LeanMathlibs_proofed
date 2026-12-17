import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.DeformationMapsOfConstantCoeff
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
universe u

section
variable {k K K' K'' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem preservesCoordinates_rename {σ σ' : Type} (e : σ ≃ σ') {η : SeminormPoint vk K''} (C : FramedSemistableRing η) {τ : PowerSeriesHom vk K'' σ} {τ₂ : PowerSeriesHom vk K'' σ'}
    (h : ∀ f, τ₂ f = renameEquiv K'' e (τ f)) (hK : C.PreservesCoordinates τ) : C.PreservesCoordinates τ₂ := by
  refine ⟨fun f hf => ?_, fun l => ?_, fun l => ?_⟩
  · rw [h]; exact hasCoeffsIn_renameEquiv e _ (hK.1 f hf)
  · obtain ⟨w, hw, hw1, he⟩ := hK.2.1 l
    refine ⟨renameEquiv K'' e w, hasCoeffsIn_renameEquiv e _ hw, by rw [renameEquiv_eq_rename, constantCoeff_rename, hw1], ?_⟩
    rw [h, he, map_mul, renameEquiv_eq_rename, rename_C]
  · obtain ⟨w, hw, hw1, he⟩ := hK.2.2 l
    refine ⟨renameEquiv K'' e w, hasCoeffsIn_renameEquiv e _ hw, by rw [renameEquiv_eq_rename, constantCoeff_rename, hw1], ?_⟩
    rw [h, he, map_mul, renameEquiv_eq_rename, rename_C]

theorem isDeformationMap_of_isVariableTorus (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {s : ℕ} {i' : K' →ₐ[k] K''} {v : Fin s → K''} (hV : IsPurelyTranscendentalBy i' v) {b : Fin s}
    {τ : PowerSeriesHom vk K'' Unit} (hT : IsVariableTorus i' v b τ) : IsDeformationMap τ := by
  refine isDeformationMap_of_constantCoeff_eq hPowerSeriesExtensionProperties hV τ (fun f => by rw [hT.1, constantCoeff_C]) (fun b' => ?_)
  rw [hT.2]; split_ifs <;> simp

theorem isDeformationMap_and_preservesCoordinates_of_comp (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {s : ℕ} {i : K →ₐ[k] K'} {u : K'} (hVu : IsPurelyTranscendentalBy i ![u]) {i' : K' →ₐ[k] K''}
    {v : Fin s → K''} (hV : IsPurelyTranscendentalBy i' v) {q : LocalPresentation vk K} {q' : LocalPresentation vk K'} (hI : ExtendsPresentationFixingVars i ![u] q q')
    {τ' : PowerSeriesHom vk K'' (Fin q.N)} (hE : IsExtensionFixing (i'.comp i) (Fin.cons (i' u) v) q.τ τ') :
    IsDeformationMap τ' ∧ ∀ {η : SeminormPoint vk K''} (C : FramedSemistableRing η), (∀ τ'' : PowerSeriesHom vk K'' (Fin q'.N), IsExtensionFixing i' v q'.τ τ'' → C.PreservesCoordinates τ'') →
      C.PreservesCoordinates τ' := by
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases q' with ⟨N', τq, id0', T', ε', fixT', lev'⟩
  dsimp only at h hc hv ⊢
  subst h
  have : IsDomain (MvPowerSeries (Fin q.N) K'') := NoZeroDivisors.to_isDomain _
  have key : (mapAlgHom (σ := Fin q.N) i').comp τq = τ'.comp i' := by
    refine algHom_ext_of_isPurelyTranscendentalBy_single hPowerSeriesExtensionProperties hVu _ _ (fun g => ?_) ?_
    · ext d
      obtain ⟨_, hd⟩ := hc ⟨g, Algebra.mem_top⟩ d
      simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
      rw [show i' (i g) = (i'.comp i) g from rfl, hE.1 g d]
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hd ⊢
      rw [show (⊤ : Subalgebra vk.integer K).val ⟨g, Algebra.mem_top⟩ = g from rfl] at hd
      rw [hd]; simp
    · have h0 := hv 0
      have h1 := hE.2 0
      simp only [Matrix.cons_val_zero, Fin.cons_zero] at h0 h1
      simp only [AlgHom.comp_apply, mapAlgHom_apply, h0, h1, map_C]
      rfl
  have hE' : IsExtensionFixing i' v τq τ' := by
    refine ⟨fun f d => ?_, fun b => ?_⟩
    · have := congrArg (coeff d) (DFunLike.congr_fun key f)
      simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at this
      exact this.symm
    · have := hE.2 (Fin.succ b)
      simpa using this
  exact ⟨isDeformationMap_of_isExtensionFixing hPowerSeriesExtensionProperties hV id0' hE', fun C hC => hC τ' hE'⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
