import Desingularization.SemistableReduction.LevelSubgroups.ConjugateAutomorphism
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries

namespace Conjugation

lemma tensorSupNorm_cmp_eq {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : PowerSeriesModel p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτu0 : ∀ m, constantCoeff (τu m) = 0)
    (hτc : ∀ m, τ (Fin.castLE hj m) = extendVars hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h))
    {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h₀ : Fin r → S₀.M) :
    tensorSupNorm S hj (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) (fun s => (⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ : S.M)) =
      tensorSupNorm S₀ hj c h₀ := by
  unfold tensorSupNorm
  have hs := hasSubst_of_constantCoeff_zero hτ0
  have e : ∀ s, extendVars hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) * S.Φ ⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ =
      subst τ (extendVars hj (c s) * S₀.Φ (h₀ s)) := fun s => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτu0, ← subst_extendVars hj hτ0 hτu0 hτc, hΦ (h₀ s) _ rfl, subst_mul hs]
  rw [Finset.sum_congr rfl fun s _ => e s, ← coe_substAlgHom hs, ← map_sum, coe_substAlgHom hs]
  exact supN_subst_of_isAut hτ hτ0
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBdd_extendVars hj (hc s)) ⟨_, S₀.vc.contr (h₀ s)⟩)

end Conjugation

theorem exists_injective_isDeckTransformation_initialState {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : PowerSeriesModel p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτu : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτc : ∀ m, τ (Fin.castLE hj m) = extendVars hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h)) :
    ∃ F : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), ∀ δ, IsDeckTransformation S hj δ →
      IsDeckTransformation S₀ hj (F δ) ∧ displacementNorm (F δ) ≤ displacementNorm δ ∧ ∀ δ', IsDeckTransformation S hj δ' → F δ = F δ' → δ = δ' := by
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτu
  have hτu0 : ∀ m, constantCoeff (τu m) = 0 := fun m => by rw [← constantCoeff_extendVars hj, ← hτc, hτ0]
  have hb : ∀ m, baseMap S hj m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (baseMap S₀ hj m) := fun m => by
    have e := hΦ ⟨t (Fin.castLE hj m), S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
      ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl
    unfold baseMap
    rw [e, eq_extendVars_of_varsSubset_lt hj (S₀.base ⟨Fin.castLE hj m, m.2⟩), subst_extendVars hj hτ0 hτu0 hτc, fiberCoeff_extendVars_zero,
      fiberCoeff_extendVars_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτu0]
  have hbB : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S₀ hj m) := fun m =>
    ⟨_, fun J => by unfold baseMap; rw [coeff_fiberCoeff_eq_coeff_add]; exact S₀.vc.contr _ _⟩
  refine ⟨Conjugation.conjugate σ τu, fun δ hδ => ⟨⟨Conjugation.isAut_conjugate hσ hτu hδ.1, fun m => ?_, fun r c h₀ hc => ?_⟩,
    Conjugation.displacementNorm_conjugate_le hQ hσ hτu h2 hδ.1, fun δ' hδ' hF => funext fun i => ?_⟩⟩
  · have hd := hδ.2.1 m
    rw [hb] at hd
    rw [← Conjugation.cmp_cmp_cancel hσ hτu h2 (isBdd_cmp_of_isAut (Conjugation.isAut_conjugate hσ hτu hδ.1) (hbB m)),
      Conjugation.cmp_cmp_conjugate hσ hτu h1 hδ.1 (hbB m), hd, Conjugation.cmp_cmp_cancel hσ hτu h2 (hbB m)]
  · have hc' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Conjugation.conjugate σ τu δ) (c s)) := fun s =>
      isBdd_cmp_of_isAut (Conjugation.isAut_conjugate hσ hτu hδ.1) (hc s)
    have hk : (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Conjugation.conjugate σ τu δ) (c s))) = fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) :=
      funext fun s => Conjugation.cmp_cmp_conjugate hσ hτu h1 hδ.1 (hc s)
    rw [← Conjugation.tensorSupNorm_cmp_eq hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc' h₀, hk,
      hδ.2.2 r _ _ (fun s => isBdd_cmp_of_isAut hτu (hc s)),
      Conjugation.tensorSupNorm_cmp_eq hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc h₀]
  · rw [Conjugation.eq_cmp_cmp_conjugate hσ hτu h1 hδ.1 i, hF, ← Conjugation.eq_cmp_cmp_conjugate hσ hτu h1 hδ'.1 i]

end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
