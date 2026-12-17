import Desingularization.SemistableReduction.LocalDominatingModels.PureTranscendentalBasis
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.BallPresentationCoeffsIndependent
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
universe u
variable {k : Type u} [Field k]

theorem exists_subst_expand_eq_of_isBallPresentation (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) (hSep : BirationalAlgebra.LogCharts.LogCoordSeparatingTranscendenceBasis k)
    (hTP : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') (T : K') (hv : IsPureTranscendentalBasis i ![T]) {π : Desingularization.LogRegularModels.IdealSheaf k K} (hπ : ∀ R, π R ⊆ R) {y : Subalgebra k K}
    (hy : BirationalAlgebra.IsPoint y) {z : Subalgebra k K'} (hTz : T ∈ z) (hyz : y.map i ≤ z) {q₁ q₂ : LocalPresentation k K'}
    (h₁ : IsBallPresentation i π y ![T] T q₁) (h₂ : IsBallPresentation i π y ![T] T q₂) :
    ∃ g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K', HasZeroConstantCoeffIn (z : Set K') g ∧ ∀ f, q₂.τ f = subst g (q₁.τ f) := by
  obtain ⟨-, hv₁, C₁, e₁, he₁, hy₁, hW₁⟩ := h₁
  obtain ⟨-, hv₂, C₂, e₂, he₂, hy₂, hW₂⟩ := h₂
  have hπR := hπ y
  have hne := exists_mem_ne_zero_of_logCoordinates hMonoidMonomialsAreMonomial hy hπR C₁
  obtain ⟨τ₁, hm₁, hT₁, -⟩ := (hTP K π y hy C₁).1 1
  obtain ⟨τ₂, hm₂, hT₂, -⟩ := (hTP K π y hy C₂).1 1
  have hk₂ := preservesCoeffs_of_isLogTranslation hTP hy C₂ τ₂ hm₂ hT₂
  have hp₂ := hasCoeffsIn_radical_of_isLogTranslation hA hK hMonoidMonomialsAreMonomial hTP hy hπR C₂ τ₂ hm₂ hT₂
  have hnc := hasZeroConstantCoeffIn_substitutionOfHom hA hK hMonoidMonomialsAreMonomial C₁ τ₂ hy hπR hne hm₂ hk₂ hp₂
  have hψ := expand_apply_eq_rescaleRenameAlgHom hB hSep i T hy C₂ τ₂ hm₂ hT₂ q₂ e₂ he₂ hy₂ hW₂
  set x : Fin q₁.N → K' := fun j => i (logCoordFamily C₁ (e₁.symm j)) with hx
  set ε : Fin q₁.N → Bool := fun j => unitCoordIndicator C₁ (e₁.symm j) with hε
  set g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K' := fun j => rescaleDivByVar i T e₂.symm (substitutionOfHom C₁ τ₂ (e₁.symm j)) with hg
  have hsepA : IsSeparablyGenerated k (logCoordFamily C₁) := by
    apply BallPresentations.isSeparablyGenerated_of_range_eq _ (LogSubmersiveTaylorSubstitution.isSeparablyGenerated_logCoordFamily hSep hy C₁)
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  have hsep : IsSeparablyGenerated k (Sum.elim x (fun _ : Unit => T)) :=
    BallPresentations.isSeparablyGenerated_of_range_eq (BallPresentations.range_sumElim_reindex e₁.symm (fun a => i (logCoordFamily C₁ a)) T).symm
      (isSeparablyGenerated_sumElim_of_isPureTranscendentalBasis i T (logCoordFamily C₁) hv hsepA)
  have htr : TranslatesCoords q₁.τ x ε X T := by
    intro j
    obtain ⟨a, rfl⟩ := e₁.surjective j
    simp only [hx, hε, Equiv.symm_apply_apply]
    rcases a with a | a | a
    · simpa [logCoordFamily, unitCoordIndicator] using he₁ a
    · simpa [logCoordFamily, unitCoordIndicator] using hy₁ a
    · simpa [logCoordFamily, unitCoordIndicator] using hW₁ a
  have hT1 : q₁.τ T = C T := by simpa using hv₁ 0
  have hT2 : q₂.τ T = C T := by simpa using hv₂ 0
  have hform : ∀ j, q₂.τ (x j) = if ε j then C (x j) * (1 + C T * g j) else C (x j) + C T * g j := by
    intro j
    simp only [hx, hε, hg]
    rw [hψ, BallPresentations.rescaleRenameAlgHom_apply, apply_logCoordFamily_eq_substitutionOfHom C₁ τ₂ (e₁.symm j)]
    have h0 := (hnc (e₁.symm j)).2
    split_ifs
    · simp only [map_mul, map_add, map_one, BallPresentations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaleDivByVar i T e₂.symm _ h0]
    · simp only [map_add, map_one, BallPresentations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaleDivByVar i T e₂.symm _ h0]
  refine ⟨g, fun j => ⟨hasCoeffsIn_rescaleDivByVar i T e₂.symm (hnc _).1 hTz hyz, constantCoeff_rescaleDivByVar i T e₂.symm _⟩, ?_⟩
  exact hB.fac q₁.τ q₂.τ x ε (fun _ : Unit => T) T g q₁.id0 q₂.id0 hsep htr (fun _ => ⟨hT1, hT2⟩)
    (fun j => constantCoeff_rescaleDivByVar i T e₂.symm _) hform

end Desingularization.SemistableReduction.Cubes.BallPresentationCoeffsIndependent
