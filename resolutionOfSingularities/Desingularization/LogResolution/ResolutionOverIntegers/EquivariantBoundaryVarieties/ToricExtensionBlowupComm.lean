import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup
universe u

theorem toricExtensionBlowupComm_of_toricExtensionIsVariety (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hX : ToricExtensionIsVariety k) : ToricExtensionBlowupComm k := by
  intro K _ _ _ j F c₀ hc K' _ _ _ _ μ htr hadj J hJ
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨G', hG'⟩ := toricExtensionGradingExists k K j F.G K' μ htr hadj
  have hO := toricExtensionDominatesUnique k hB hV
  obtain ⟨hcv, _, hch⟩ := hX K j F c₀ hc K' μ G' htr hadj hG'
  have hch₁ : ∀ (A : Subalgebra k K) (S : Set K), IsNormalAffineChart A → F.G.IsHomogeneous A → spec A ⊆ normalizedBlowup F.X J →
      S ⊆ (A : Set K) → (∀ f ∈ S, f ∈ F.G.pc 0) → (∀ R ∈ spec A, pullback F.X F.π R = spanIn R S) →
      spec (toricExtensionChart A S c₀ μ) = {R' | R' ∈ cube (normalizedBlowup F.X J) (pullback F.X F.π) c₀ μ ∧ mapToExtensionField A ≤ R'} :=
    fun A S h1 h2 h3 h4 h5 h6 =>
      ((hX K j (blowupFrame hB hV hI hN F hJ) c₀ hc K' μ G' htr hadj hG').2.2 A S h1 h2 h3 h4 h5 h6).2.2.1
  obtain ⟨hJi, hJinv, _⟩ := hJ
  have setup : ∀ R₀ ∈ F.X, ∃ (A : Subalgebra k K) (S T : Set K), A ≤ R₀ ∧ spec A ⊆ F.X ∧ IsGeneratedOn A J T ∧
      (∀ t ∈ T, t ≠ 0) ∧ spec (toricExtensionChart A S c₀ μ) ⊆ cube F.X F.π c₀ μ ∧
      (∀ R', R' ∈ cube F.X F.π c₀ μ → mapToExtensionField A ≤ R' → R' ∈ spec (toricExtensionChart A S c₀ μ)) ∧
      IsGeneratedOn (toricExtensionChart A S c₀ μ) (pullToExtension F.X J) (algebraMap K K' '' T) ∧
      ∀ t ∈ T, spec (toricExtensionChart (normalizedBlowupChart A T t) S c₀ μ) =
        {R' | R' ∈ cube (normalizedBlowup F.X J) (pullback F.X F.π) c₀ μ ∧ mapToExtensionField (normalizedBlowupChart A T t) ≤ R'} := by
    intro R₀ hR₀
    obtain ⟨A, hA, hAi, hR₀A, hAX, S, hSA, hS0, hSg⟩ := F.πdeg0 R₀ hR₀
    obtain ⟨T, hTf, hTg, hTh, hT0, _⟩ := hI.inv_fin hJi hJinv hA hAi hAX
    obtain ⟨_, _, hDeq, _⟩ := hch A S hA hAi hAX hSA hS0 hSg
    refine ⟨A, S, T, le_of_mem_spec hR₀A, hAX, hTg, hT0, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hDeq]; exact fun R' h => h.1
    · intro R' h1 h2; rw [hDeq]; exact ⟨h1, h2⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact le_normalization _ (Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin
        (Or.inl ⟨f, hTg.1 hf, rfl⟩))))
    · intro R' hR'
      rw [hDeq] at hR'
      obtain ⟨hloc, R₂, _, _, huniq⟩ := hO K j F c₀ hc K' μ htr hadj R' hR'.1
      obtain ⟨R₁, ⟨hR₁A, hd₁⟩, _⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) (mapToExtensionField_le_iff.1 hR'.2)
      have h12 : R₁ = R₂ := huniq R₁ (hAX hR₁A) hd₁
      exact pullToExtension_eq_of_dominates_unique (hAX hR₁A) hd₁ (fun R₃ hR₃ hd₃ => (huniq R₃ hR₃ hd₃).trans h12.symm)
        (hTg.2 R₁ hR₁A)
    · intro t ht
      have hBc := hN.blc_chart (s := t) hA hTf
      exact hch₁ _ S hBc.1 (hBc.2 F.G hAi hTh (hTh t ht))
        (fun R' hR' => ((hN.charts F.var hAX hTg).2 ⟨t, ht, hT0 t ht, hR'⟩).1)
        (fun f hf => le_normalizedBlowupChart A T t (hSA hf)) hS0 (fun R' hR' => pullback_eq_spanIn_of_mem_normalizedBlowupChart hB hI F.var hAX hSg hR')
  ext R'
  constructor
  · intro hR'
    obtain ⟨R₁, hR₁, _, _, _, _, _, _, hd⟩ := id hR'
    obtain ⟨_, R₀, hR₀, hd₀, _⟩ := hO K j F c₀ hc K' μ htr hadj R₁ hR₁
    obtain ⟨A, S, T, hAR₀, _, _, _, hDsub, hDmem, hgen, hBeq⟩ := setup R₀ hR₀
    have hR₁D := hDmem R₁ hR₁ (mapToExtensionField_le_iff.2 (hAR₀.trans hd₀.1))
    obtain ⟨_, ⟨t, ht, rfl⟩, _, hR'B⟩ := (hN.charts hcv hDsub hgen).1
      ⟨hR', (le_of_mem_spec hR₁D).trans hd.1⟩
    rw [normalizedBlowupChart_toricExtensionChart hB, hBeq t ht] at hR'B
    exact hR'B.1
  · intro hR'
    obtain ⟨_, R₂, hR₂, hd₂, _⟩ := toricExtensionDominatesUnique k hB hV K j (blowupFrame hB hV hI hN F ⟨hJi, hJinv, ‹_›⟩) c₀ hc
      K' μ htr hadj R' hR'
    obtain ⟨R₀, hR₀, hd₀⟩ := (hN.var F.var hJi).2.1.1 R₂ hR₂
    obtain ⟨A, S, T, hAR₀, hAX, hTg, hT0, hDsub, _, hgen, hBeq⟩ := setup R₀ hR₀
    obtain ⟨t, ht, _, hR₂B⟩ := (hN.charts F.var hAX hTg).1 ⟨hR₂, hAR₀.trans hd₀.1⟩
    have hR'B : R' ∈ spec (toricExtensionChart (normalizedBlowupChart A T t) S c₀ μ) := by
      rw [hBeq t ht]
      exact ⟨hR', mapToExtensionField_le_iff.2 ((le_of_mem_spec hR₂B).trans hd₂.1)⟩
    rw [← normalizedBlowupChart_toricExtensionChart hB] at hR'B
    exact ((hN.charts hcv hDsub hgen).2 ⟨_, ⟨t, ht, rfl⟩,
      (map_ne_zero (algebraMap K K')).2 (hT0 t ht), hR'B⟩).1

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
