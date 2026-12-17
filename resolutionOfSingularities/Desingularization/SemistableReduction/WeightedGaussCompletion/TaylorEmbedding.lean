import Desingularization.SemistableReduction.WeightedGaussCompletion.PowComponents
import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

noncomputable def renameSumEmpty (n : ℕ) : MvPowerSeries (Fin n ⊕ Fin 0) P →ₐ[P] MvPowerSeries (Fin n) P :=
  MvPowerSeries.rename (Equiv.sumEmpty (Fin n) (Fin 0))

lemma norm_coeff_renameSumEmpty_le {f : MvPowerSeries (Fin n ⊕ Fin 0) P} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ I, ‖coeff I f‖ ≤ C) (I : Fin n →₀ ℕ) : ‖coeff I (renameSumEmpty n f)‖ ≤ C := by
  unfold renameSumEmpty
  rw [coeff_rename]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i

lemma coeff_renameSumEmpty_embDomain (f : MvPowerSeries (Fin n ⊕ Fin 0) P) (I : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain (Equiv.sumEmpty (Fin n) (Fin 0)).toEmbedding I) (renameSumEmpty n f) = coeff I f := by
  unfold renameSumEmpty
  exact coeff_embDomain_rename (Equiv.sumEmpty (Fin n) (Fin 0)).toEmbedding f I

lemma isBounded_renameSumEmpty {f : MvPowerSeries (Fin n ⊕ Fin 0) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (renameSumEmpty n f) := by
  obtain ⟨C, hC⟩ := hf
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, norm_coeff_renameSumEmpty_le h0 hC⟩

lemma supNorm_renameSumEmpty {f : MvPowerSeries (Fin n ⊕ Fin 0) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (renameSumEmpty n f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_coeff_renameSumEmpty_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf))
  · apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    intro I
    rw [← coeff_renameSumEmpty_embDomain]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_renameSumEmpty hf) _

lemma renameSumEmpty_subst_X_inl (f : MvPowerSeries (Fin n) P) :
    renameSumEmpty n (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) f) = f := by
  have e : subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) f =
      rename Sum.inl f := (rename_eq_subst Sum.inl f).symm
  rw [e]
  unfold renameSumEmpty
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

lemma isBounded_renameSumEmpty_taylor (T : AffinoidFrames.TangentSetting p η n 0 j) (y : T.KK) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (renameSumEmpty n (T.taylor y)) :=
  isBounded_renameSumEmpty ⟨‖y‖, T.norm_coeff_taylor_le y⟩

lemma supNorm_renameSumEmpty_taylor (T : AffinoidFrames.TangentSetting p η n 0 j) (y : T.KK) : Desingularization.NonarchimedeanAnalysis.supNorm (renameSumEmpty n (T.taylor y)) = ‖y‖ := by
  rw [supNorm_renameSumEmpty ⟨‖y‖, T.norm_coeff_taylor_le y⟩]
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (T.norm_coeff_taylor_le y))
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (⟨‖y‖, T.norm_coeff_taylor_le y⟩ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.taylor y)) 0
  rwa [coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor] at this

noncomputable def taylorEmbedding (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) : T.KK →+* G.E :=
  G.ψ.comp (((renameSumEmpty n).toRingHom.comp T.taylor).codRestrict G.O fun y => (G.O_eq _).2 (isBounded_renameSumEmpty_taylor T y))

lemma taylorEmbedding_apply (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (y : T.KK) :
    taylorEmbedding T G y = G.ψ ⟨renameSumEmpty n (T.taylor y), (G.O_eq _).2 (isBounded_renameSumEmpty_taylor T y)⟩ := rfl

lemma norm_taylorEmbedding (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (y : T.KK) : ‖taylorEmbedding T G y‖ = ‖y‖ := by
  rw [taylorEmbedding_apply, G.iso]
  exact supNorm_renameSumEmpty_taylor T y

lemma isBounded_tangent (T : AffinoidFrames.TangentSetting p η n 0 j) (h : K) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.Φ h) := ⟨‖η h‖, T.vc.contr h⟩

lemma taylorEmbedding_algHom (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (h : K) :
    taylorEmbedding T G ⟨η h, T.L_le h⟩ = G.ψ ⟨T.Φ h, (G.O_eq _).2 (isBounded_tangent T h)⟩ := by
  rw [taylorEmbedding_apply]
  congr 2
  rw [T.taylor_map_eq_subst h, renameSumEmpty_subst_X_inl]
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
