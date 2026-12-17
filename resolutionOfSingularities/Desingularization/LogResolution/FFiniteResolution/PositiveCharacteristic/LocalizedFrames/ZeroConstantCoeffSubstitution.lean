import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.SeparableExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
universe u
variable {k : Type u} [Field k]

theorem exists_hasZeroConstantCoeffIn_subst_of_isBallPresentation (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) (hSep : BirationalSubalgebras.LogCharts.LogCoordIsPBasis k)
    (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') (T : K') (hv : IsAlgIndepGenerators i ![T]) {π : IdealSheaf k K} (hπ : ∀ R, π R ⊆ R) {y : Subalgebra k K}
    (hy : BirationalSubalgebras.IsPoint y) {z : Subalgebra k K'} (hTz : T ∈ z) (hyz : y.map i ≤ z) {q₁ q₂ : LocalPresentation k K'}
    (h₁ : IsBallPresentation i π y ![T] T q₁) (h₂ : IsBallPresentation i π y ![T] T q₂) :
    ∃ g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K', HasZeroConstantCoeffIn (z : Set K') g ∧ ∀ f, q₂.τ f = subst g (q₁.τ f) := by
  obtain ⟨-, hv₁, C₁, e₁, he₁, hy₁, hW₁⟩ := h₁
  obtain ⟨-, hv₂, C₂, e₂, he₂, hy₂, hW₂⟩ := h₂
  have hπR := hπ y
  have hne := exists_mem_ne_zero_of_logCoordinates hMonomialsMemMono hy hπR C₁
  obtain ⟨τ₁, hm₁, hT₁, -⟩ := (hTP K π y hy C₁).1 1
  obtain ⟨τ₂, hm₂, hT₂, -⟩ := (hTP K π y hy C₂).1 1
  have hk₂ := preserves_of_isLogTaylorTranslation hTP hy C₂ τ₂ hm₂ hT₂
  have hp₂ := hasCoeffsIn_radicalIn_of_isLogTaylorTranslation hA hK hMonomialsMemMono hTP hy hπR C₂ τ₂ hm₂ hT₂
  have hnc := noConstantCoeff_coordinateIncrement hA hK hMonomialsMemMono C₁ τ₂ hy hπR hne hm₂ hk₂ hp₂
  have hψ := expansion_map_eq_rescaleRenameAlgHom hB hSep i T hy C₂ τ₂ hm₂ hT₂ q₂ e₂ he₂ hy₂ hW₂
  set x : Fin q₁.N → K' := fun j => i (coordinates C₁ (e₁.symm j)) with hx
  set ε : Fin q₁.N → Bool := fun j => isMonomialCoordinate C₁ (e₁.symm j) with hε
  set g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K' := fun j => rescaledQuotientSeries i T e₂.symm (substitution C₁ τ₂ (e₁.symm j)) with hg
  have hsepA : GeneratesOverPthPowers k (coordinates C₁) := by
    apply BallTranslations.generatesOverPthPowers_of_range_eq _ (TaylorSubstitutionOfLogSubmersive.coordinates_separablyGenerate hSep hy C₁)
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  have hsep : GeneratesOverPthPowers k (Sum.elim x (fun _ : Unit => T)) :=
    BallTranslations.generatesOverPthPowers_of_range_eq (BallTranslations.range_sumElim_reindex e₁.symm (fun a => i (coordinates C₁ a)) T).symm
      (generatesOverPthPowers_sumElim_of_isAlgIndepGenerators i T (coordinates C₁) hv hsepA)
  have htr : Translates q₁.τ x ε X T := by
    intro j
    obtain ⟨a, rfl⟩ := e₁.surjective j
    simp only [hx, hε, Equiv.symm_apply_apply]
    rcases a with a | a | a
    · simpa [coordinates, isMonomialCoordinate] using he₁ a
    · simpa [coordinates, isMonomialCoordinate] using hy₁ a
    · simpa [coordinates, isMonomialCoordinate] using hW₁ a
  have hT1 : q₁.τ T = C T := by simpa using hv₁ 0
  have hT2 : q₂.τ T = C T := by simpa using hv₂ 0
  have hform : ∀ j, q₂.τ (x j) = if ε j then C (x j) * (1 + C T * g j) else C (x j) + C T * g j := by
    intro j
    simp only [hx, hε, hg]
    rw [hψ, BallTranslations.rescaleRenameAlgHom_apply, apply_coordinates_eq C₁ τ₂ (e₁.symm j)]
    have h0 := (hnc (e₁.symm j)).2
    split_ifs
    · simp only [map_mul, map_add, map_one, BallTranslations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaledQuotientSeries i T e₂.symm _ h0]
    · simp only [map_add, map_one, BallTranslations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaledQuotientSeries i T e₂.symm _ h0]
  refine ⟨g, fun j => ⟨hasCoeffsIn_rescaledQuotientSeries i T e₂.symm (hnc _).1 hTz hyz, constantCoeff_rescaledQuotientSeries i T e₂.symm _⟩, ?_⟩
  exact hB.fac q₁.τ q₂.τ x ε (fun _ : Unit => T) T g q₁.id0 q₂.id0 hsep htr (fun _ => ⟨hT1, hT2⟩)
    (fun j => constantCoeff_rescaledQuotientSeries i T e₂.symm _) hform

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
