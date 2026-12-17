import Desingularization.SemistableReduction.PolydiscInvariance.Directions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall.VariableRenaming
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ τ : Type}

noncomputable def rename (e : σ ≃ τ) (B : SeriesAlgHom k K σ) : SeriesAlgHom k K τ :=
  ((renameEquiv K e).toAlgHom.restrictScalars k).comp B

theorem rename_apply (e : σ ≃ τ) (B : SeriesAlgHom k K σ) (f : K) : rename e B f = MvPowerSeries.rename e (B f) := rfl

theorem coeff_rename_eq_coeff_equivMapDomain_symm (e : σ ≃ τ) (F : MvPowerSeries σ K) (d : τ →₀ ℕ) :
    coeff d (MvPowerSeries.rename e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext i
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    simp only [Function.comp_def, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact (DFunLike.congr_fun (Finsupp.mapDomain_id (v := d)) i).symm
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename (R := K) e.toEmbedding F _

theorem coeff_equivMapDomain_rename_apply (e : σ ≃ τ) (B : SeriesAlgHom k K σ) (f : K) (d : σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain e d) (rename e B f) = coeff d (B f) := by
  rw [rename_apply, coeff_rename_eq_coeff_equivMapDomain_symm]
  rw [← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]

theorem degree_equivMapDomain (e : σ ≃ τ) (d : σ →₀ ℕ) : Finsupp.degree (Finsupp.equivMapDomain e d) = Finsupp.degree d := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

theorem prod_const_pow_equivMapDomain (e : σ ≃ τ) (d : σ →₀ ℕ) (c : K) :
    ((Finsupp.equivMapDomain e d).prod fun _ m => c ^ m) = d.prod fun _ m => c ^ m := by
  rw [Finsupp.prod_equivMapDomain]

theorem radiusPow_const_equivMapDomain (e : σ ≃ τ) (d : σ →₀ ℕ) (r : ℝ) :
    radiusPow (fun _ => r) (Finsupp.equivMapDomain e d) = radiusPow (fun _ : σ => r) d := by
  unfold radiusPow
  rw [Finsupp.prod_equivMapDomain]

theorem isDeformation_rename (e : σ ≃ τ) {B : SeriesAlgHom k K σ} (h : IsDeformation B) : IsDeformation (rename e B) := by
  intro f
  rw [rename_apply, constantCoeff_rename]
  exact h f

theorem isCoordinateBall_rename [Fintype σ] [Fintype τ] (e : σ ≃ τ) {B : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool}
    (h : IsCoordinateBall k B x ε) : IsCoordinateBall k (rename e B) (x ∘ e.symm) (ε ∘ e.symm) := by
  obtain ⟨hm, hs, ht, htr, hne⟩ := h
  refine ⟨isDeformation_rename e hm, ?_, ?_, ?_, ?_⟩
  · intro f
    have hr : Set.range (x ∘ e.symm) = Set.range x := e.symm.surjective.range_comp x
    rw [hr]
    exact hs f
  · rw [ht, Fintype.card_congr e]
  · intro i
    simp only [Function.comp_apply, rename_apply]
    rw [htr (e.symm i)]
    split_ifs <;> simp
  · intro i hi
    exact hne _ hi

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall.VariableRenaming
