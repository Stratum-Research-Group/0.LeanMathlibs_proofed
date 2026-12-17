import Desingularization.SemistableReduction.SncBlowups.VariableTorusDeformation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
universe u

section
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem isDeformation_and_kept_of_isVariableTorus_zero (hDeformationExtension : DeformationExtensionProperties k) {s : ℕ} {i : K →ₐ[k] K'} {u : K'} (hVu : IsPureTranscendentalExtension i ![u]) {i' : K' →ₐ[k] K''}
    {v : Fin s → K''} (hV : IsPureTranscendentalExtension i' v) {τu : SeriesAlgHom k K' (Fin 1)} (hm : IsDeformation τu) (h1 : ∀ f, τu (i f) = C (i f))
    (h2 : τu u = C u * (1 + X 0)) {τ' : SeriesAlgHom k K'' Unit} (hT : IsVariableTorus (i'.comp i) (Fin.cons (i' u) v) 0 τ') :
    IsDeformation τ' ∧ ∀ {η : Desingularization.LogRegularModels.SeminormPoint k K''} (C : LogCoordinateSystem η), (∀ τ'' : SeriesAlgHom k K'' (Fin 1), ExtendsFixing i' v τu τ'' → C.PreservesChart τ'') →
      C.PreservesChart τ' := by
  let e : Fin 1 ≃ Unit := Equiv.ofUnique (Fin 1) Unit
  let τ'' : SeriesAlgHom k K'' (Fin 1) := ((renameEquiv K'' e.symm).toAlgHom.restrictScalars k).comp τ'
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
    refine algHom_ext_of_eq_on_base_and_var hDeformationExtension hVu _ _ (fun g => ?_) ?_
    · simp only [AlgHom.comp_apply, mapAlgHom_apply, h1, map_C, hτ]
      rw [show i' (i g) = (i'.comp i) g from rfl, hT.1 g, rename_C]
      rfl
    · simp only [AlgHom.comp_apply, mapAlgHom_apply, h2, map_mul, map_C, map_add, map_one, map_X, hτ, hu,
        rename_C, rename_X]
      have : e.symm () = 0 := Subsingleton.elim _ _
      rw [this]
      rfl
  have hE : ExtendsFixing i' v τu τ'' := by
    refine ⟨fun f d => ?_, fun b => by rw [hτ, hvb, rename_C]⟩
    have := congrArg (coeff d) (DFunLike.congr_fun key f)
    simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at this
    exact this.symm
  refine ⟨isDeformation_of_constantCoeff_eq hDeformationExtension hV τ' (fun f => ?_) (fun b => by rw [hvb, constantCoeff_C]), fun C hC => ?_⟩
  · rw [hback, renameEquiv_eq_rename, constantCoeff_rename]
    exact isDeformation_of_extendsFixing hDeformationExtension hV hm hE (i' f)
  · exact kept_of_rename e C hback (hC τ'' hE)

theorem isVariableTorus_of_succ (hDeformationExtension : DeformationExtensionProperties k) {s : ℕ} {i : K →ₐ[k] K'} {u : K'} (hVu : IsPureTranscendentalExtension i ![u]) {i' : K' →ₐ[k] K''}
    {v : Fin s → K''} {b : Fin s} {τ' : SeriesAlgHom k K'' Unit} (hT : IsVariableTorus (i'.comp i) (Fin.cons (i' u) v) b.succ τ') :
    IsVariableTorus i' v b τ' := by
  have : IsDomain (MvPowerSeries Unit K'') := NoZeroDivisors.to_isDomain _
  refine ⟨fun f => ?_, fun b' => ?_⟩
  · have key : τ'.comp i' = (IsScalarTower.toAlgHom k K'' (MvPowerSeries Unit K'')).comp i' := by
      refine algHom_ext_of_eq_on_base_and_var hDeformationExtension hVu _ _ (fun g => ?_) ?_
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
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
