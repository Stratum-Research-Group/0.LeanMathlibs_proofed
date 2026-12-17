import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PowerSeriesMapAlgHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isDeformationMap_variableTorus (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) (b : Fin s) :
    ∃ τ : PowerSeriesHom vk K' (Fin 1), IsDeformationMap τ ∧ (∀ f, τ (i f) = C (i f)) ∧
      ∀ b', τ (v b') = if b' = b then C (v b') * (1 + X 0) else C (v b') := by
  obtain ⟨τ, hm, hi, hv⟩ := hPowerSeriesExtension.ext i v ((ExtensionFixing.const vk (Fin 1)).comp i)
    (fun b' => if b' = b then C (v b') * (1 + X 0) else C (v b')) hV.1 hV.2
    (fun f => by simp [ExtensionFixing.const_apply]) (fun a => by split_ifs <;> simp)
  exact ⟨τ, hm, fun f => by rw [hi f]; simp [ExtensionFixing.const_apply], hv⟩

@[reducible] noncomputable def torusPresentationOfVar (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v)
    (b : Fin s) : LocalPresentation vk K' where
  N := 1
  τ := (exists_isDeformationMap_variableTorus hPowerSeriesExtension hV b).choose
  id0 := (exists_isDeformationMap_variableTorus hPowerSeriesExtension hV b).choose_spec.1
  T := 1
  ε := fun _ => true
  expansion_radius := by rw [map_one, map_one]
  lev := by
    obtain ⟨K₀, hK₀⟩ := hlev
    have hs := (exists_isDeformationMap_variableTorus hPowerSeriesExtension hV b).choose_spec
    refine ExtensionFixing.mapsFieldOfDefinitionToPowerSeries_of_coeff_mem_closure hV hs.1 hK₀ (fun f hf d => ?_) (fun a d => ?_)
    · have hm : i f ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v) :=
        Subfield.subset_closure (Or.inl ⟨f, hf, rfl⟩)
      rw [hs.2.1]; exact ExtensionFixing.coeff_C_mem_subfield hm d
    · have hv : v a ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v) :=
        Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
      rw [hs.2.2]; split_ifs
      · exact ExtensionFixing.coeff_C_mul_one_add_X_mem_subfield hv _ d
      · exact ExtensionFixing.coeff_C_mem_subfield hv d

theorem torusPresentationOfVar_expansion_apply_base (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) (b : Fin s) (f : K) :
    (torusPresentationOfVar hPowerSeriesExtension hlev hV b).τ (i f) = C (i f) := (exists_isDeformationMap_variableTorus hPowerSeriesExtension hV b).choose_spec.2.1 f

theorem torusPresentationOfVar_expansion_apply_var (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) (b b' : Fin s) :
    (torusPresentationOfVar hPowerSeriesExtension hlev hV b).τ (v b') = if b' = b then C (v b') * (1 + X 0) else C (v b') :=
  (exists_isDeformationMap_variableTorus hPowerSeriesExtension hV b).choose_spec.2.2 b'

def finOneEquivUnit : Fin 1 ≃ Unit := Equiv.equivPUnit (Fin 1)

theorem isVariableTorus_renameVariables_torusPresentationOfVar (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) (b : Fin s) :
    IsVariableTorus i v b (RenameVariables.renameVariables (vk := vk) finOneEquivUnit (torusPresentationOfVar hPowerSeriesExtension hlev hV b).τ) := by
  refine ⟨fun f => ?_, fun b' => ?_⟩
  · rw [RenameVariables.renameVariables_apply, torusPresentationOfVar_expansion_apply_base, rename_C]
  · rw [RenameVariables.renameVariables_apply, torusPresentationOfVar_expansion_apply_var]
    split_ifs
    · rw [map_mul, map_add, map_one, rename_C, rename_X]
    · rw [rename_C]

theorem eq_rename_torusPresentationOfVar_of_isVariableTorus (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) (b : Fin s)
    {τ' : PowerSeriesHom vk K' Unit} (h : IsVariableTorus i v b τ') : ∀ f, τ' f = rename finOneEquivUnit ((torusPresentationOfVar hPowerSeriesExtension hlev hV b).τ f) := by
  have e := ExtensionFixing.isVariableTorus_unique hV h (isVariableTorus_renameVariables_torusPresentationOfVar hPowerSeriesExtension hlev hV b)
  intro f; rw [e]; rfl

theorem preservesCoordinates_of_eq_rename {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {σ τ : Type} (e : σ ≃ τ) {B₁ : K → MvPowerSeries σ K}
    {B₂ : K → MvPowerSeries τ K} (he : ∀ f, B₂ f = rename e (B₁ f)) (h : Cr.PreservesCoordinates B₁) : Cr.PreservesCoordinates B₂ := by
  have hB : B₂ = fun f => rename e (B₁ f) := funext he
  subst hB
  exact ⟨mapsCoeffsInto_rename e h.1, fun a => scalesByUnit_rename e (h.2.1 a), fun a => scalesByUnit_rename e (h.2.2 a)⟩

theorem mapsCoeffsInto_of_eq_rename {σ τ : Type} (e : σ ≃ τ) {B₁ : K → MvPowerSeries σ K}
    {B₂ : K → MvPowerSeries τ K} (he : ∀ f, B₂ f = rename e (B₁ f)) {S : Set K} (h : MapsCoeffsInto B₁ S) : MapsCoeffsInto B₂ S := by
  have hB : B₂ = fun f => rename e (B₁ f) := funext he
  subst hB
  exact mapsCoeffsInto_rename e h

theorem rename_symm_rename {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries σ K) : rename e.symm (rename e F) = F := by
  ext d
  rw [RenameVariables.coeff_rename_equiv, RenameVariables.coeff_rename_equiv, ← Finsupp.equivMapDomain_trans]
  simp

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
