import Desingularization.SemistableReduction.PolydiscInvariance.RenamingRescaling
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isDeformation_variableTorus (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) (b : Fin s) :
    ∃ τ : SeriesAlgHom k K' (Fin 1), IsDeformation τ ∧ (∀ f, τ (i f) = C (i f)) ∧
      ∀ b', τ (v b') = if b' = b then C (v b') * (1 + X 0) else C (v b') := by
  obtain ⟨τ, hm, hi, hv⟩ := hDeformationExtensionProperties.ext i v ((ExtendedPresentation.constSeriesAlgHom k (Fin 1)).comp i)
    (fun b' => if b' = b then C (v b') * (1 + X 0) else C (v b')) hV.1 hV.2
    (fun f => by simp [ExtendedPresentation.constSeriesAlgHom_apply]) (fun a => by split_ifs <;> simp)
  exact ⟨τ, hm, fun f => by rw [hi f]; simp [ExtendedPresentation.constSeriesAlgHom_apply], hv⟩

@[reducible] noncomputable def torusPresentationOfVar (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v)
    (b : Fin s) : LocalPresentation k K' where
  N := 1
  τ := (exists_isDeformation_variableTorus hDeformationExtensionProperties hV b).choose
  id0 := (exists_isDeformation_variableTorus hDeformationExtensionProperties hV b).choose_spec.1
  T := 1
  ε := fun _ => true
  expand_radius := by rw [map_one, map_one]

theorem torusPresentationOfVar_expand_algHom (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) (b : Fin s) (f : K) :
    (torusPresentationOfVar hDeformationExtensionProperties hV b).τ (i f) = C (i f) := (exists_isDeformation_variableTorus hDeformationExtensionProperties hV b).choose_spec.2.1 f

theorem torusPresentationOfVar_expand_var (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) (b b' : Fin s) :
    (torusPresentationOfVar hDeformationExtensionProperties hV b).τ (v b') = if b' = b then C (v b') * (1 + X 0) else C (v b') :=
  (exists_isDeformation_variableTorus hDeformationExtensionProperties hV b).choose_spec.2.2 b'

def finOneEquivUnit : Fin 1 ≃ Unit := Equiv.equivPUnit (Fin 1)

theorem isVariableTorus_rename_torusPresentationOfVar (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) (b : Fin s) :
    IsVariableTorus i v b (VariableRenaming.rename finOneEquivUnit (torusPresentationOfVar hDeformationExtensionProperties hV b).τ) := by
  refine ⟨fun f => ?_, fun b' => ?_⟩
  · rw [VariableRenaming.rename_apply, torusPresentationOfVar_expand_algHom, rename_C]
  · rw [VariableRenaming.rename_apply, torusPresentationOfVar_expand_var]
    split_ifs
    · rw [map_mul, map_add, map_one, rename_C, rename_X]
    · rw [rename_C]

theorem isVariableTorus_eq_rename (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalExtension i v) (b : Fin s)
    {τ' : SeriesAlgHom k K' Unit} (h : IsVariableTorus i v b τ') : ∀ f, τ' f = rename finOneEquivUnit ((torusPresentationOfVar hDeformationExtensionProperties hV b).τ f) := by
  have e := ExtendedPresentation.isVariableTorus_unique hV h (isVariableTorus_rename_torusPresentationOfVar hDeformationExtensionProperties hV b)
  intro f
  rw [e]
  rfl

theorem preservesChart_of_eq_rename {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {σ τ : Type} (e : σ ≃ τ) {B₁ : K → MvPowerSeries σ K}
    {B₂ : K → MvPowerSeries τ K} (he : ∀ f, B₂ f = rename e (B₁ f)) (h : Cr.PreservesChart B₁) : Cr.PreservesChart B₂ := by
  have hB : B₂ = fun f => rename e (B₁ f) := funext he
  subst hB
  exact ⟨preservesCoeffs_rename e h.1, fun a => mapsToUnitMultiple_rename e (h.2 a)⟩

theorem preservesCoeffs_of_eq_rename {σ τ : Type} (e : σ ≃ τ) {B₁ : K → MvPowerSeries σ K}
    {B₂ : K → MvPowerSeries τ K} (he : ∀ f, B₂ f = rename e (B₁ f)) {S : Set K} (h : PreservesCoeffs B₁ S) : PreservesCoeffs B₂ S := by
  have hB : B₂ = fun f => rename e (B₁ f) := funext he
  subst hB
  exact preservesCoeffs_rename e h

theorem rename_symm_rename {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries σ K) : rename e.symm (rename e F) = F := by
  ext d
  rw [VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm, VariableRenaming.coeff_rename_eq_coeff_equivMapDomain_symm, ← Finsupp.equivMapDomain_trans]
  simp

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
