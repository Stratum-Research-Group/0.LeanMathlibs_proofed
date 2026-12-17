import Desingularization.SemistableReduction.SncBlowups.FaceIndices
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_face_point_trdeg_eq (hDP : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k) {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsPoint R)
    (hC : IsSncLogCoord C) (A : Finset (Fin C.r)) (B : Finset (Fin C.c)) : ∃ ξ ∈ Desingularization.LogRegularModels.spec R,
      closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' A ∪ C.y '' B) ∧ (∀ i, i ∉ A → Desingularization.LogRegularModels.IsUnitIn ξ (C.e i)) ∧
      (∀ l, l ∉ B → Desingularization.LogRegularModels.IsUnitIn ξ (C.y l)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
        Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K' := by
  have hB := subalgebraSpectrumProperties k
  obtain ⟨hloc, -, -, hNoeth, -, -, -⟩ := hB.pt hR
  haveI : IsLocalRing R := hB.loc_iff.1 hloc
  haveI : IsNoetherianRing R := hNoeth
  have hspan := span_range_parameterCoords_eq_maximalIdeal C hC
  have hdim := ringKrullDim_eq_latticeRank_add_numFreeParams hDP C hR
  set S := faceIndices A B with hS
  set p := Ideal.span (parameterCoords C hC '' (S : Set (Fin (C.r + C.c)))) with hpdef
  haveI hp : p.IsPrime := Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hspan hdim S
  have hle : R ≤ Desingularization.LogRegularModels.localizationAt R p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hU : ∀ a : R, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt R p) (a : K) ↔ a ∉ p := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp
  refine ⟨Desingularization.LogRegularModels.localizationAt R p, ⟨p, hp, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [← image_parameterCoords_faceIndices C hC A B, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.spanIn_image_eq_image_span]
    ext f
    constructor
    · rintro ⟨hf, hξ⟩
      obtain ⟨-, hnu⟩ := hξ hle
      refine ⟨⟨f, hf⟩, ?_, rfl⟩
      by_contra h
      exact hnu ((hU ⟨f, hf⟩).2 h)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, fun _ => ⟨hle x.2, fun h => (hU x).1 h hx⟩⟩
  · intro i hi
    have h1 := (hU (parameterCoords C hC (Fin.castAdd C.c i))).2
      (Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem hspan hdim S _ (by rw [hS, castAdd_mem_faceIndices_iff]; exact hi))
    simpa [parameterCoords, Fin.append_left] using h1
  · intro l hl
    have h1 := (hU (parameterCoords C hC (Fin.natAdd C.r l))).2
      (Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem hspan hdim S _ (by rw [hS, natAdd_mem_faceIndices_iff]; exact hl))
    simpa [parameterCoords, Fin.append_right] using h1
  · intro K' _ _ ρ hρ
    have hξpt : IsPoint (Desingularization.LogRegularModels.localizationAt R p) := Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.isPoint_localization hR p
    haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt R p) := hB.loc_iff.1 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp)
    obtain ⟨h, d, hdξ, htr, hsum⟩ := hDP K (Desingularization.LogRegularModels.localizationAt R p) (C.r + C.c + C.d) hξpt C.dim
    letI : Algebra R (Desingularization.LogRegularModels.localizationAt R p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime (Desingularization.LogRegularModels.localizationAt R p) p := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hp hle
    have hh : ringKrullDim (Desingularization.LogRegularModels.localizationAt R p) = (S.card : ℕ) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Desingularization.LogRegularModels.localizationAt R p), Desingularization.NormalCrossings.CoordinateIdeals.height_span_image_eq_card hspan hdim S]
      rfl
    rw [hdξ] at hh
    have hh' : h = A.card + B.card := by
      rw [← card_faceIndices A B]; exact_mod_cast hh
    have htr' : Algebra.trdeg k K' = d := by
      rw [← (Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut.residueFieldEquiv hB hρ).trdeg_eq, htr]
    rw [C.dim, htr', ← hh', ← Nat.cast_add, hsum]

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
