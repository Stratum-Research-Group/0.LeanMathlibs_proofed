import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ChartBallPreparation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ τ : Type}

noncomputable def renameVars (e : σ ≃ τ) (B : PowerSeriesHom vk K σ) : PowerSeriesHom vk K τ :=
  ((renameEquiv K e).toAlgHom.restrictScalars k).comp B

theorem renameVars_apply (e : σ ≃ τ) (B : PowerSeriesHom vk K σ) (f : K) : renameVars e B f = rename e (B f) := rfl

theorem coeff_rename_equiv (e : σ ≃ τ) (F : MvPowerSeries σ K) (d : τ →₀ ℕ) :
    coeff d (rename e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext i
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    simp only [Function.comp_def, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact (DFunLike.congr_fun (Finsupp.mapDomain_id (v := d)) i).symm
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename (R := K) e.toEmbedding F _

theorem coeff_renameVars (e : σ ≃ τ) (B : PowerSeriesHom vk K σ) (f : K) (d : σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain e d) (renameVars e B f) = coeff d (B f) := by
  rw [renameVars_apply, coeff_rename_equiv]
  rw [← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]

theorem degree_equivMapDomain (e : σ ≃ τ) (d : σ →₀ ℕ) : Finsupp.degree (Finsupp.equivMapDomain e d) = Finsupp.degree d := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

theorem prod_const_equivMapDomain (e : σ ≃ τ) (d : σ →₀ ℕ) (c : K) :
    ((Finsupp.equivMapDomain e d).prod fun _ m => c ^ m) = d.prod fun _ m => c ^ m := by
  rw [Finsupp.prod_equivMapDomain]

theorem radiusPow_const_equivMapDomain (e : σ ≃ τ) (d : σ →₀ ℕ) (r : ℝ) :
    radiusPow (fun _ => r) (Finsupp.equivMapDomain e d) = radiusPow (fun _ : σ => r) d := by
  unfold radiusPow
  rw [Finsupp.prod_equivMapDomain]

theorem isDeformationMap_renameVars (e : σ ≃ τ) {B : PowerSeriesHom vk K σ} (h : IsDeformationMap B) : IsDeformationMap (renameVars e B) := by
  intro f
  rw [renameVars_apply, constantCoeff_rename]
  exact h f

theorem isTranslationBall_renameVars [Fintype σ] [Fintype τ] (e : σ ≃ τ) {B : PowerSeriesHom vk K σ} {x : σ → K} {ε : σ → Bool}
    (h : IsTranslationBall vk B x ε) : IsTranslationBall vk (renameVars e B) (x ∘ e.symm) (ε ∘ e.symm) := by
  obtain ⟨hm, hs, ht, htr, hne⟩ := h
  refine ⟨isDeformationMap_renameVars e hm, ?_, ?_, ?_, ?_⟩
  · intro f
    have hr : Set.range (x ∘ e.symm) = Set.range x := e.symm.surjective.range_comp x
    rw [hr]
    exact hs f
  · rw [ht, Fintype.card_congr e]
  · intro i
    simp only [Function.comp_apply, renameVars_apply]
    rw [htr (e.symm i)]
    split_ifs <;> simp
  · intro i hi
    exact hne _ hi

theorem mapsCoeffsInto_rescaleBy_of_renameVars (e : σ ≃ τ) {B : PowerSeriesHom vk K σ} {H : K} {S : Set K}
    (h : MapsCoeffsInto (rescaleBy (fun _ => H) (renameVars e B)) S) : MapsCoeffsInto (rescaleBy (fun _ => H) B) S := by
  intro f hf d
  have h1 := h f hf (Finsupp.equivMapDomain e d)
  simp only [rescaleBy, coeff_rescale] at h1 ⊢
  rwa [coeff_renameVars, prod_const_equivMapDomain] at h1

theorem isBoundedOnPolydisc_of_renameVars (e : σ ≃ τ) {w : SeminormPoint vk K} {B : PowerSeriesHom vk K σ} {f : K} {m t : ℝ}
    (h : IsBoundedOnPolydisc w (fun _ => m) (renameVars e B f) t) : IsBoundedOnPolydisc w (fun _ => m) (B f) t := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have h1 := h.1 (Finsupp.equivMapDomain e d)
    rwa [coeff_renameVars] at h1
  · have h1 := h.2 (Finsupp.equivMapDomain e d)
    rwa [coeff_renameVars, radiusPow_const_equivMapDomain] at h1

theorem isGaussPointOfBall_of_renameVars (e : σ ≃ τ) {η η₁ : SeminormPoint vk K} {B : PowerSeriesHom vk K σ} {A : Subalgebra vk.integer K} {m : ℝ}
    (h : IsGaussPointOfBall η (renameVars e B) A m η₁) : IsGaussPointOfBall η B A m η₁ := by
  refine ⟨h.1, fun f hf => ⟨isBoundedOnPolydisc_of_renameVars e (h.2 f hf).1, ?_⟩⟩
  obtain ⟨d, hd⟩ := (h.2 f hf).2
  refine ⟨Finsupp.equivMapDomain e.symm d, ?_⟩
  have h1 : coeff d (renameVars e B f) = coeff (Finsupp.equivMapDomain e.symm d) (B f) := by
    rw [renameVars_apply, coeff_rename_equiv]
  rw [← h1, degree_equivMapDomain]
  exact hd

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables
