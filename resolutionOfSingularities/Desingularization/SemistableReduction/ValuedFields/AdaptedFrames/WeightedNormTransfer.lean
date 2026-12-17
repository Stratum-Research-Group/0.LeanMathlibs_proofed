import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Conjugation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

namespace Conjugation

lemma weightedNorm_transfer {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : ChartPredatum p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → series n Q) (τu : Fin j → series j Q) (hτ : IsAutomorphism τ)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτu0 : ∀ m, constantCoeff (τu m) = 0)
    (hτc : ∀ m, τ (Fin.castLE hj m) = chartLift hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h))
    {r : ℕ} (c : Fin r → series j Q) (hc : ∀ s, IsBounded (c s)) (h₀ : Fin r → S₀.M) :
    chartWeight S hj (fun s => comparison τu (c s)) (fun s => (⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ : S.M)) =
      chartWeight S₀ hj c h₀ := by
  unfold chartWeight
  have hs := hasSubst_of_constantCoeff_zero hτ0
  have e : ∀ s, chartLift hj (comparison τu (c s)) * S.Φ ⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ =
      subst τ (chartLift hj (c s) * S₀.Φ (h₀ s)) := fun s => by
    rw [comp_eq_subst hτu0, ← subst_lift hj hτ0 hτu0 hτc, hΦ (h₀ s) _ rfl, subst_mul hs]
  rw [Finset.sum_congr rfl fun s _ => e s, ← coe_substAlgHom hs, ← map_sum, coe_substAlgHom hs]
  exact supNorm_subst_automorphism hτ hτ0
    (hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_mul (isBounded_embed hj (hc s)) ⟨_, S₀.vc.contr (h₀ s)⟩)

end Conjugation

theorem isDeckTransformation_conj {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] (hQ : LargeAction k Q) {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : ChartPredatum p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → series n Q) (τu : Fin j → series j Q) (hτ : IsAutomorphism τ) (hτu : IsAutomorphism τu)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτc : ∀ m, τ (Fin.castLE hj m) = chartLift hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h)) :
    ∃ F : (Fin j → series j Q) → (Fin j → series j Q), ∀ δ, IsDeckTransformation S hj δ →
      IsDeckTransformation S₀ hj (F δ) ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm (F δ) ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ ∧ ∀ δ', IsDeckTransformation S hj δ' → F δ = F δ' → δ = δ' := by
  obtain ⟨σ, hσ, h1, h2⟩ := isAutomorphism_inv hτu
  have hτu0 : ∀ m, constantCoeff (τu m) = 0 := fun m => by rw [← constantCoeff_embed hj, ← hτc, hτ0]
  have hb : ∀ m, beta S hj m = comparison τu (beta S₀ hj m) := fun m => by
    have e := hΦ ⟨t (Fin.castLE hj m), S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
      ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl
    unfold beta
    rw [e, eq_embed_of_varsIn hj (S₀.base ⟨Fin.castLE hj m, m.2⟩), subst_lift hj hτ0 hτu0 hτc, valuation_coeff_lift_zero,
      valuation_coeff_lift_zero, comp_eq_subst hτu0]
  have hbB : ∀ m, IsBounded (beta S₀ hj m) := fun m =>
    ⟨_, fun J => by unfold beta; rw [coeff_varChange]; exact S₀.vc.contr _ _⟩
  refine ⟨Conjugation.conjugate σ τu, fun δ hδ => ⟨⟨Conjugation.isAutomorphism_conjugate hσ hτu hδ.1, fun m => ?_, fun r c h₀ hc => ?_⟩,
    Conjugation.weightedSupNorm_conjugate_le hQ hσ hτu h2 hδ.1, fun δ' hδ' hF => funext fun i => ?_⟩⟩
  · have hd := hδ.2.1 m
    rw [hb] at hd
    rw [← Conjugation.cancel_conj hσ hτu h2 (hasBoundedCoeffs_comp_automorphism (Conjugation.isAutomorphism_conjugate hσ hτu hδ.1) (hbB m)),
      Conjugation.exists_conjugate_of_isDeck hσ hτu h1 hδ.1 (hbB m), hd, Conjugation.cancel_conj hσ hτu h2 (hbB m)]
  · have hc' : ∀ s, IsBounded (comparison (Conjugation.conjugate σ τu δ) (c s)) := fun s =>
      hasBoundedCoeffs_comp_automorphism (Conjugation.isAutomorphism_conjugate hσ hτu hδ.1) (hc s)
    have hk : (fun s => comparison τu (comparison (Conjugation.conjugate σ τu δ) (c s))) = fun s => comparison δ (comparison τu (c s)) :=
      funext fun s => Conjugation.exists_conjugate_of_isDeck hσ hτu h1 hδ.1 (hc s)
    rw [← Conjugation.weightedNorm_transfer hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc' h₀, hk,
      hδ.2.2 r _ _ (fun s => hasBoundedCoeffs_comp_automorphism hτu (hc s)),
      Conjugation.weightedNorm_transfer hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc h₀]
  · rw [Conjugation.difference_eq hσ hτu h1 hδ.1 i, hF, ← Conjugation.difference_eq hσ hτu h1 hδ'.1 i]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
