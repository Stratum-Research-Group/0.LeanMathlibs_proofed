import Desingularization.LogResolution.AdditivePolynomials.ConjugateDeckTransformation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
universe u

namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

namespace Conjugation

lemma tensorNorm_comp_eq {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : TangentModelData p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτu0 : ∀ m, constantCoeff (τu m) = 0)
    (hτc : ∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h))
    {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h₀ : Fin r → S₀.M) :
    tensorNorm S hj (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) (fun s => (⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ : S.M)) =
      tensorNorm S₀ hj c h₀ := by
  unfold tensorNorm
  have hs := hasSubst_of_constantCoeff_zero hτ0
  have e : ∀ s, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) * S.Φ ⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ =
      subst τ (baseToAll hj (c s) * S₀.Φ (h₀ s)) := fun s => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτu0, ← subst_baseToAll hj hτ0 hτu0 hτc, hΦ (h₀ s) _ rfl, subst_mul hs]
  rw [Finset.sum_congr rfl fun s _ => e s, ← coe_substAlgHom hs, ← map_sum, coe_substAlgHom hs]
  exact supNorm_subst_of_isPolydiscAutomorphism hτ hτ0
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_baseToAll hj (hc s)) ⟨_, S₀.vc.contr (h₀ s)⟩)

end Conjugation

theorem exists_injective_isDeckTransformation_displacement_le {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : TangentModelData p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτu : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτc : ∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h)) :
    ∃ F : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), ∀ δ, IsDeckTransformation S hj δ →
      IsDeckTransformation S₀ hj (F δ) ∧ displacement (F δ) ≤ displacement δ ∧ ∀ δ', IsDeckTransformation S hj δ' → F δ = F δ' → δ = δ' := by
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτu
  have hτu0 : ∀ m, constantCoeff (τu m) = 0 := fun m => by rw [← constantCoeff_baseToAll hj, ← hτc, hτ0]
  have hb : ∀ m, baseMap S hj m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (baseMap S₀ hj m) := fun m => by
    have e := hΦ ⟨t (Fin.castLE hj m), S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
      ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl
    unfold baseMap
    rw [e, eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (S₀.base ⟨Fin.castLE hj m, m.2⟩), subst_baseToAll hj hτ0 hτu0 hτc, fiberCoeff_baseToAll_zero,
      fiberCoeff_baseToAll_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτu0]
  have hbB : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S₀ hj m) := fun m =>
    ⟨_, fun J => by unfold baseMap; rw [coeff_fiberCoeff]; exact S₀.vc.contr _ _⟩
  refine ⟨Conjugation.conjugate σ τu, fun δ hδ => ⟨⟨Conjugation.isPolydiscAutomorphism_conjugate hσ hτu hδ.1, fun m => ?_, fun r c h₀ hc => ?_⟩,
    Conjugation.displacement_conjugate_le hQ hσ hτu h2 hδ.1, fun δ' hδ' hF => funext fun i => ?_⟩⟩
  · have hd := hδ.2.1 m
    rw [hb] at hd
    rw [← Conjugation.comp_comp_of_comp_eq_X hσ hτu h2 (hasBoundedCoeffs_comp (Conjugation.isPolydiscAutomorphism_conjugate hσ hτu hδ.1) (hbB m)),
      Conjugation.comp_comp_conjugate hσ hτu h1 hδ.1 (hbB m), hd, Conjugation.comp_comp_of_comp_eq_X hσ hτu h2 (hbB m)]
  · have hc' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Conjugation.conjugate σ τu δ) (c s)) := fun s =>
      hasBoundedCoeffs_comp (Conjugation.isPolydiscAutomorphism_conjugate hσ hτu hδ.1) (hc s)
    have hk : (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Conjugation.conjugate σ τu δ) (c s))) = fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) :=
      funext fun s => Conjugation.comp_comp_conjugate hσ hτu h1 hδ.1 (hc s)
    rw [← Conjugation.tensorNorm_comp_eq hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc' h₀, hk,
      hδ.2.2 r _ _ (fun s => hasBoundedCoeffs_comp hτu (hc s)),
      Conjugation.tensorNorm_comp_eq hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc h₀]
  · rw [Conjugation.eq_comp_comp_conjugate hσ hτu h1 hδ.1 i, hF, ← Conjugation.eq_comp_comp_conjugate hσ hτu h1 hδ'.1 i]

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
