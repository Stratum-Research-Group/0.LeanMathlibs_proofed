import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.RescaledTaylorExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.BallPresentationCoeffsIndependent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_subst_expansion_eq_of_isBallPresentation (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsNonUnit : CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk) (hSep : CommutativeAlgebra.LogCharts.LogCoordIsSeparatingTranscendenceBasis vk)
    (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') (T : K') (hv : IsPureTranscendentalGeneratedBy i ![T]) {π : IdealSheaf vk K} (hπ : ∀ R, π R ⊆ R) {y : Subalgebra vk.integer K}
    (hy : CommutativeAlgebra.IsPoint y) {z : Subalgebra vk.integer K'} (hTz : T ∈ z) (hyz : y.map (i.restrictScalars vk.integer) ≤ z) {q₁ q₂ : LocalPresentation vk K'}
    (h₁ : IsBallPresentation i π y ![T] T q₁) (h₂ : IsBallPresentation i π y ![T] T q₂) :
    ∃ g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K', HasCoeffsInWithoutConstant (z : Set K') g ∧ ∀ f, q₂.τ f = subst g (q₁.τ f) := by
  obtain ⟨-, hv₁, C₁, e₁, he₁, hy₁, hW₁⟩ := h₁
  obtain ⟨-, hv₂, C₂, e₂, he₂, hy₂, hW₂⟩ := h₂
  have hπR := hπ y
  have hne := exists_mem_idealSheaf_ne_zero hTermMemMonomialsNonUnit hy hπR C₁
  obtain ⟨τ₂, hm₂, hT₂, -⟩ := (hTP K π y hy C₂).1 1
  have hk₂ := mapsCoeffsInto_of_isLogTranslation hTP hy C₂ τ₂ hm₂ hT₂
  have hp₂ := hasCoeffsIn_radical_of_isLogTranslation hA hK hTermMemMonomialsNonUnit hTP hy hπR C₂ τ₂ hm₂ hT₂
  have hsep₂ : IsSeparablyGenerated vk (logCoords C₂.e C₂.y C₂.W) := by
    unfold IsSeparablyGenerated logCoords
    intro f
    have := (hSep K π y hy C₂).2
    exact @Algebra.IsSeparable.isSeparable _ _ _ _ _ this f
  have htr₂ : IsTranslationBy τ₂ (logCoords C₂.e C₂.y C₂.W) (logCoordIsMonomial C₂.r C₂.c C₂.d) X 1 := by
    intro a
    rcases a with a | a | a
    · simp [logCoords, logCoordIsMonomial, hT₂.1 a]
    · simp [logCoords, logCoordIsMonomial, hT₂.2.1 a]
    · simp [logCoords, logCoordIsMonomial, hT₂.2.2 a]
  have hlev₂ : MapsFieldOfDefinitionToPowerSeries vk ⇑τ₂ := hTL (logCoords C₂.e C₂.y C₂.W) (logCoordIsMonomial C₂.r C₂.c C₂.d) τ₂ hm₂ htr₂ hsep₂ (essFiniteType_of_isPoint hy)
  have hnc := hasCoeffsInWithoutConstant_substitution hA hK hTermMemMonomialsNonUnit C₁ τ₂ hy hπR hne hm₂ hlev₂ hk₂ hp₂
  have hψ := expansion_apply_eq_rescaledTaylorAlgHom hB hSep i T hy C₂ τ₂ hm₂ hT₂ q₂ e₂ he₂ hy₂ hW₂
  set x : Fin q₁.N → K' := fun j => i (coordinates C₁ (e₁.symm j)) with hx
  set ε : Fin q₁.N → Bool := fun j => isUnitCoordinate C₁ (e₁.symm j) with hε
  set g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K' := fun j => rescaledQuotientSeries i T e₂.symm (substitution C₁ τ₂ (e₁.symm j)) with hg
  have hsepA : IsSeparablyGenerated vk (coordinates C₁) := by
    apply BallTranslations.isSeparablyGenerated_of_range_eq _ (LogSubmersiveTaylorSubstitution.isSeparablyGenerated_coordinates hSep hy C₁)
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  have hsep : IsSeparablyGenerated vk (Sum.elim x (fun _ : Unit => T)) :=
    BallTranslations.isSeparablyGenerated_of_range_eq (BallTranslations.range_sumElim_comp_equiv e₁.symm (fun a => i (coordinates C₁ a)) T).symm
      (isSeparablyGenerated_sumElim i T (coordinates C₁) hv hsepA)
  have htr : IsTranslationBy q₁.τ x ε X T := by
    intro j
    obtain ⟨a, rfl⟩ := e₁.surjective j
    simp only [hx, hε, Equiv.symm_apply_apply]
    rcases a with a | a | a
    · simpa [coordinates, isUnitCoordinate] using he₁ a
    · simpa [coordinates, isUnitCoordinate] using hy₁ a
    · simpa [coordinates, isUnitCoordinate] using hW₁ a
  have hT1 : q₁.τ T = C T := by simpa using hv₁ 0
  have hT2 : q₂.τ T = C T := by simpa using hv₂ 0
  have hform : ∀ j, q₂.τ (x j) = if ε j then C (x j) * (1 + C T * g j) else C (x j) + C T * g j := by
    intro j
    simp only [hx, hε, hg]
    rw [hψ, BallTranslations.rescaledTaylorAlgHom_apply, apply_coordinates_eq_substitution C₁ τ₂ (e₁.symm j)]
    have h0 := (hnc (e₁.symm j)).2
    split_ifs
    · simp only [map_mul, map_add, map_one, BallTranslations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaledQuotientSeries i T e₂.symm _ h0]
    · simp only [map_add, map_one, BallTranslations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaledQuotientSeries i T e₂.symm _ h0]
  refine ⟨g, fun j => ⟨hasCoeffsIn_rescaledQuotientSeries i T e₂.symm (hnc _).1 hTz hyz, constantCoeff_rescaledQuotientSeries i T e₂.symm _⟩, ?_⟩
  exact hB.fac q₁.τ q₂.τ x ε (fun _ : Unit => T) T g q₁.id0 q₂.id0 hsep htr (fun _ => ⟨hT1, hT2⟩)
    (fun j => constantCoeff_rescaledQuotientSeries i T e₂.symm _) hform

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.BallPresentationCoeffsIndependent
