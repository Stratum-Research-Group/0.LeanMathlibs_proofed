import Desingularization.SemistableReduction.SncBlowups.ConstantCoeffDeformation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
universe u

section
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem kept_of_rename {σ σ' : Type} (e : σ ≃ σ') {η : Desingularization.LogRegularModels.SeminormPoint k K''} (C : LogCoordinateSystem η) {τ : SeriesAlgHom k K'' σ} {τ₂ : SeriesAlgHom k K'' σ'}
    (h : ∀ f, τ₂ f = renameEquiv K'' e (τ f)) (hK : C.PreservesChart τ) : C.PreservesChart τ₂ := by
  refine ⟨fun f hf => ?_, fun l => ?_⟩
  · rw [h]
    exact hasCoeffsIn_renameEquiv e _ (hK.1 f hf)
  · obtain ⟨w, hw, hw1, he⟩ := hK.2 l
    refine ⟨renameEquiv K'' e w, hasCoeffsIn_renameEquiv e _ hw, by rw [renameEquiv_eq_rename, constantCoeff_rename, hw1], ?_⟩
    rw [h, he, map_mul, renameEquiv_eq_rename, rename_C]

theorem isDeformation_of_isVariableTorus (hDeformationExtension : DeformationExtensionProperties k) {s : ℕ} {i' : K' →ₐ[k] K''} {v : Fin s → K''} (hV : IsPureTranscendentalExtension i' v) {b : Fin s}
    {τ : SeriesAlgHom k K'' Unit} (hT : IsVariableTorus i' v b τ) : IsDeformation τ := by
  refine isDeformation_of_constantCoeff_eq hDeformationExtension hV τ (fun f => by rw [hT.1, constantCoeff_C]) (fun b' => ?_)
  rw [hT.2]
  split_ifs <;> simp

theorem isDeformation_and_kept_of_extendsFixing_comp (hDeformationExtension : DeformationExtensionProperties k) {s : ℕ} {i : K →ₐ[k] K'} {u : K'} (hVu : IsPureTranscendentalExtension i ![u]) {i' : K' →ₐ[k] K''}
    {v : Fin s → K''} (hV : IsPureTranscendentalExtension i' v) {q : LocalPresentation k K} {q' : LocalPresentation k K'} (hI : InducesFixing i ![u] q q')
    {τ' : SeriesAlgHom k K'' (Fin q.N)} (hE : ExtendsFixing (i'.comp i) (Fin.cons (i' u) v) q.τ τ') :
    IsDeformation τ' ∧ ∀ {η : Desingularization.LogRegularModels.SeminormPoint k K''} (C : LogCoordinateSystem η), (∀ τ'' : SeriesAlgHom k K'' (Fin q'.N), ExtendsFixing i' v q'.τ τ'' → C.PreservesChart τ'') →
      C.PreservesChart τ' := by
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases q' with ⟨N', τq, id0', T', ε', fixT'⟩
  dsimp only at h hc hv ⊢
  subst h
  have : IsDomain (MvPowerSeries (Fin q.N) K'') := NoZeroDivisors.to_isDomain _
  have key : (mapAlgHom (σ := Fin q.N) i').comp τq = τ'.comp i' := by
    refine algHom_ext_of_eq_on_base_and_var hDeformationExtension hVu _ _ (fun g => ?_) ?_
    · ext d
      obtain ⟨_, hd⟩ := hc ⟨g, Algebra.mem_top⟩ d
      simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
      rw [show i' (i g) = (i'.comp i) g from rfl, hE.1 g d]
      simp only [AlgHom.comp_apply] at hd ⊢
      rw [show (⊤ : Subalgebra k K).val ⟨g, Algebra.mem_top⟩ = g from rfl] at hd
      rw [hd]
      simp
    · have h0 := hv 0
      have h1 := hE.2 0
      simp only [Matrix.cons_val_zero, Fin.cons_zero] at h0 h1
      simp only [AlgHom.comp_apply, mapAlgHom_apply, h0, h1, map_C]
      rfl
  have hE' : ExtendsFixing i' v τq τ' := by
    refine ⟨fun f d => ?_, fun b => ?_⟩
    · have := congrArg (coeff d) (DFunLike.congr_fun key f)
      simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at this
      exact this.symm
    · have := hE.2 (Fin.succ b)
      simpa using this
  exact ⟨isDeformation_of_extendsFixing hDeformationExtension hV id0' hE', fun C hC => hC τ' hE'⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
