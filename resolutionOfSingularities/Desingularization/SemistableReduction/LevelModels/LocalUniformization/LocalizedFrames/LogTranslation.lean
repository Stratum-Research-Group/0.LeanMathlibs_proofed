import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem essFiniteType_of_isPoint {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (h : CommutativeAlgebra.IsPoint R) :
    Algebra.EssFiniteType k K := by
  obtain ⟨A, ⟨⟨s, hs⟩, hfr, -⟩, -⟩ := h
  refine IntermediateField.fg_top_iff.1 ⟨s, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  have hle : ∀ z ∈ A, z ∈ IntermediateField.adjoin k (s : Set K) := fun z hz => by
    rw [← hs] at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin k _ hx
    | algebraMap c => exact (IntermediateField.adjoin k (s : Set K)).algebraMap_mem (c : k)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  exact div_mem (hle a ha) (hle b hb)

theorem essFiniteType_of_isPureTranscendentalGeneratedBy {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {l : ℕ}
    {v : Fin l → K'} (hv : IsPureTranscendentalGeneratedBy i v) (hK : Algebra.EssFiniteType k K) : Algebra.EssFiniteType k K' := by
  classical
  obtain ⟨s, hs⟩ := IntermediateField.fg_top_iff.2 hK
  refine IntermediateField.fg_top_iff.1 ⟨s.image i ∪ Finset.univ.image v, ?_⟩
  rw [← hv.2]
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    intro x hx
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    rcases hx with ⟨y, -, rfl⟩ | hx
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr hx
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨y, rfl⟩ | ⟨a, rfl⟩)
    · have hy : y ∈ IntermediateField.adjoin k (s : Set K) := by rw [hs]; trivial
      have h2 : i y ∈ (IntermediateField.adjoin k (s : Set K)).map i := ⟨y, hy, rfl⟩
      rw [IntermediateField.adjoin_map] at h2
      refine IntermediateField.adjoin.mono k _ _ ?_ h2
      intro z hz
      simp only [Finset.coe_union, Finset.coe_image]
      exact Or.inl hz
    · apply IntermediateField.subset_adjoin
      simp

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isTranslationBy_logCoords_of_isLogTranslation {K : Type u} [Field K] [Algebra k K] {πR : Set K} {R : Subalgebra vk.integer K} (c : LogCoordinates R πR)
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hτ : IsLogTranslation c 1 τ) :
    BallFamilies.IsTranslationBy τ (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordIsMonomial c.r c.c c.d) X 1 := by
  intro a
  rcases a with a | a | a
  · simp [BallFamilies.logCoords, BallFamilies.logCoordIsMonomial, hτ.1 a]
  · simp [BallFamilies.logCoords, BallFamilies.logCoordIsMonomial, hτ.2.1 a]
  · simp [BallFamilies.logCoords, BallFamilies.logCoordIsMonomial, hτ.2.2 a]

theorem isSeparablyGenerated_logCoords (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (hR : CommutativeAlgebra.IsPoint R) (c : LogCoordinates R (π R)) : BallFamilies.IsSeparablyGenerated vk (BallFamilies.logCoords c.e c.y c.W) := by
  unfold BallFamilies.IsSeparablyGenerated BallFamilies.logCoords
  intro f
  have := (L.sepBasis K π R hR c).2
  exact @Algebra.IsSeparable.isSeparable _ _ _ _ _ this f

theorem mapsFieldOfDefinitionToPowerSeries_of_isLogTranslation (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf vk K}
    {R : Subalgebra vk.integer K} (hR : CommutativeAlgebra.IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : IsLogTranslation c 1 τ) : MapsFieldOfDefinitionToPowerSeries vk ⇑τ :=
  FC.transLev (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordIsMonomial c.r c.c c.d) τ h0 (isTranslationBy_logCoords_of_isLogTranslation c τ hτ) (isSeparablyGenerated_logCoords L hR c) (essFiniteType_of_isPoint hR)

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
