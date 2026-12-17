import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ConvergentSeries
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

noncomputable def renormalization (n : ℕ) : MvPowerSeries (Fin n ⊕ Fin 0) P →ₐ[P] MvPowerSeries (Fin n) P :=
  MvPowerSeries.rename (Equiv.sumEmpty (Fin n) (Fin 0))

lemma coeff_rename_le {f : MvPowerSeries (Fin n ⊕ Fin 0) P} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ I, ‖coeff I f‖ ≤ C) (I : Fin n →₀ ℕ) : ‖coeff I (renormalization n f)‖ ≤ C := by
  unfold renormalization
  rw [coeff_rename]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i

lemma coeff_rename_of_embedding (f : MvPowerSeries (Fin n ⊕ Fin 0) P) (I : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain (Equiv.sumEmpty (Fin n) (Fin 0)).toEmbedding I) (renormalization n f) = coeff I f := by
  unfold renormalization
  exact coeff_embDomain_rename (Equiv.sumEmpty (Fin n) (Fin 0)).toEmbedding f I

lemma hasBoundedCoeffs_rename {f : MvPowerSeries (Fin n ⊕ Fin 0) P} (hf : IsBounded f) : IsBounded (renormalization n f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, coeff_rename_le ((norm_nonneg _).trans (hC 0)) hC⟩

lemma supNorm_rename {f : MvPowerSeries (Fin n ⊕ Fin 0) P} (hf : IsBounded f) : supNorm (renormalization n f) = supNorm f := by
  apply le_antisymm
  · exact supNorm_le (supNorm_nonneg _) (coeff_rename_le (supNorm_nonneg _) (norm_coeff_le_supNorm hf))
  · apply supNorm_le (supNorm_nonneg _)
    intro I
    rw [← coeff_rename_of_embedding]
    exact norm_coeff_le_supNorm (hasBoundedCoeffs_rename hf) _

lemma rename_inl (f : MvPowerSeries (Fin n) P) :
    renormalization n (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) f) = f := by
  have e : subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) f =
      rename Sum.inl f := (rename_eq_subst Sum.inl f).symm
  rw [e]
  unfold renormalization
  rw [rename_rename]
  have : (⇑(Equiv.sumEmpty (Fin n) (Fin 0)) ∘ Sum.inl) = id := by
    funext m; rfl
  ext I
  rw [coeff_rename]
  simp only [this, Finsupp.mapDomain_id]
  rw [Finset.sum_eq_single I]
  · intro b hb hbI
    simp at hb
    exact absurd hb hbI
  · intro h; simp at h
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}

lemma hasBoundedCoeffs_taylor (T : AffineSemistableModels.ReductionSetting p η n 0 j) (y : T.KK) : IsBounded (renormalization n (T.taylorExpansion y)) :=
  hasBoundedCoeffs_rename ⟨‖y‖, T.taylorExpansion_le y⟩

lemma supNorm_taylor (T : AffineSemistableModels.ReductionSetting p η n 0 j) (y : T.KK) : supNorm (renormalization n (T.taylorExpansion y)) = ‖y‖ := by
  rw [supNorm_rename ⟨‖y‖, T.taylorExpansion_le y⟩]
  apply le_antisymm (supNorm_le (norm_nonneg _) (T.taylorExpansion_le y))
  have := norm_coeff_le_supNorm (⟨‖y‖, T.taylorExpansion_le y⟩ : IsBounded (T.taylorExpansion y)) 0
  rwa [coeff_zero_eq_constantCoeff_apply, T.taylorExpansion_coeff] at this

noncomputable def thetaSeries (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) : T.KK →+* G.E :=
  G.ψ.comp (((renormalization n).toRingHom.comp T.taylorExpansion).codRestrict G.O fun y => (G.O_eq _).2 (hasBoundedCoeffs_taylor T y))

lemma translation_apply (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (y : T.KK) :
    thetaSeries T G y = G.ψ ⟨renormalization n (T.taylorExpansion y), (G.O_eq _).2 (hasBoundedCoeffs_taylor T y)⟩ := rfl

lemma norm_translation (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (y : T.KK) : ‖thetaSeries T G y‖ = ‖y‖ := by
  rw [translation_apply, G.iso]
  exact supNorm_taylor T y

lemma hasBoundedCoeffs_series (T : AffineSemistableModels.ReductionSetting p η n 0 j) (h : K) : IsBounded (T.Φ h) := ⟨‖η h‖, T.vc.contr h⟩

lemma translation_linear (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (h : K) :
    thetaSeries T G ⟨η h, T.L_le h⟩ = G.ψ ⟨T.Φ h, (G.O_eq _).2 (hasBoundedCoeffs_series T h)⟩ := by
  rw [translation_apply]
  congr 2
  rw [T.taylorExpansion_length h, rename_inl]
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
