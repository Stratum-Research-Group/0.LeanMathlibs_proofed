import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparableGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_ballLocalPresentation_of_mapsFieldOfDefinition (hB : PowerSeriesExtensionProperties vk) (hE : ExtensionMapsFieldOfDefinitionToPowerSeries vk) (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom vk K σ) (hv : IsPureTranscendentalGeneratedBy i ![T]) (hm : IsDeformationMap τ₀) (ht : IsTranslationBy τ₀ x ε X 1) (hs : IsSeparablyGenerated vk x)
    (hlv : MapsFieldOfDefinitionToPowerSeries vk ⇑τ₀) :
    ∃ (p : LocalPresentation vk K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.HasGroupLaw := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  obtain ⟨τ, hτm, hτi, hτv⟩ := hB.ext i ![T] (rescaledTaylorAlgHom i T e τ₀) (fun _ => C T) hv.1 hv.2
    (constantCoeff_rescaledTaylorAlgHom i T e τ₀ hm) (by intro a; rw [Fin.fin_one_eq_zero a]; simp)
  have hTT : τ T = C T := by simpa using hτv 0
  have hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by
    classical
    obtain ⟨K₀, hK₀, hK₀τ⟩ := hlv
    have hT : T ∈ Subfield.closure (i '' (K₀ : Set K) ∪ Set.range ![T]) :=
      Subfield.subset_closure (Or.inr ⟨0, rfl⟩)
    refine hE i ![T] (rescaledTaylorAlgHom i T e τ₀) (fun _ => C T) τ hv.1 hv.2 ⟨K₀, hK₀, fun f hf d => ?_, fun a d => ?_⟩ hτi hτv
    · rw [coeff_rescaledTaylorAlgHom]
      exact mul_mem (pow_mem hT _) (Subfield.subset_closure (Or.inl ⟨_, hK₀τ f hf _, rfl⟩))
    · show coeff d (C T : MvPowerSeries (Fin (Fintype.card σ)) K') ∈ _
      rw [coeff_C]; split_ifs
      · exact hT
      · exact zero_mem _
  let p : LocalPresentation vk K' := ⟨Fintype.card σ, τ, hτm, T, fun a => ε (e a), hTT, hlev⟩
  have htr : IsTranslationBy p.τ (fun a => i (x (e a))) (fun a => ε (e a)) X T := fun b => by
    show τ (i (x (e b))) = _
    rw [hτi]; exact rescaledTaylorAlgHom_apply_of_isTranslationBy i T e τ₀ x ε ht b
  refine ⟨p, e, ⟨rfl, htr⟩, fun a => rfl, ?_⟩
  exact hB.grp p (fun a => i (x (e a))) (fun _ : Unit => T)
    (isSeparablyGenerated_of_range_eq (range_sumElim_comp_equiv e (fun a => i (x a)) T).symm (isSeparablyGenerated_sumElim i T x hv hs)) htr (fun _ => hTT)

theorem expansion_comp_eq_rescaledTaylorAlgHom (hB : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom vk K σ) (p : LocalPresentation vk K') (e : Fin p.N ≃ σ) (hm : IsDeformationMap τ₀) (ht : IsTranslationBy τ₀ x ε X 1)
    (hs : IsSeparablyGenerated vk x) (hb : IsBallTranslation i x ε T p e) : p.τ.comp i = rescaledTaylorAlgHom i T e τ₀ := by
  refine hB.uniq x (p.τ.comp i) (rescaledTaylorAlgHom i T e τ₀) hs (fun f => ?_) (fun a => ?_)
  · rw [AlgHom.comp_apply, p.id0, constantCoeff_rescaledTaylorAlgHom i T e τ₀ hm]
  · rw [AlgHom.comp_apply]
    have h1 := hb.2 (e.symm a)
    have h2 := rescaledTaylorAlgHom_apply_of_isTranslationBy i T e τ₀ x ε ht (e.symm a)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2]

theorem coeff_expansion_eq (hB : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom vk K σ) (p : LocalPresentation vk K') (e : Fin p.N ≃ σ) (hm : IsDeformationMap τ₀) (ht : IsTranslationBy τ₀ x ε X 1)
    (hs : IsSeparablyGenerated vk x) (hb : IsBallTranslation i x ε T p e) (f : K) (d : Fin p.N →₀ ℕ) :
    coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  have h := expansion_comp_eq_rescaledTaylorAlgHom hB i T x ε τ₀ p e hm ht hs hb
  rw [← coeff_rescaledTaylorAlgHom i T e τ₀ f d, ← h, AlgHom.comp_apply]

theorem isBallPresentation_iff (i : K →ₐ[k] K') (T : K') (π : IdealSheaf vk K) (y : Subalgebra vk.integer K) (p : LocalPresentation vk K') :
    IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) T p e := by
  constructor
  · rintro ⟨hT, -, c, e', he, hy, hW⟩
    refine ⟨c, e'.symm, hT, fun a => ?_⟩
    obtain ⟨s, rfl⟩ := e'.surjective a
    simp only [Equiv.symm_apply_apply]
    rcases s with j | j | j <;> simp [logCoords, logCoordIsMonomial, he, hy, hW]
  · rintro ⟨c, e, hT, htr⟩
    refine ⟨hT, fun a => ?_, c, e.symm, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · rw [Fin.fin_one_eq_zero a]
      simp only [Matrix.cons_val_zero]
      rw [← hT]; exact p.expansion_radius
    · simpa [logCoords, logCoordIsMonomial] using htr (e.symm (Sum.inl a))
    · simpa [logCoords, logCoordIsMonomial] using htr (e.symm (Sum.inr (Sum.inl a)))
    · simpa [logCoords, logCoordIsMonomial] using htr (e.symm (Sum.inr (Sum.inr a)))

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
