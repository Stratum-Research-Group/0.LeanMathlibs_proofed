import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.FaceIndices
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_closureIdeal_eq_spanIn_face_of_trdeg [Desingularization.LogResolution.FFiniteCharPos k] (hDP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hR : IsPoint R)
    (hC : IsSimpleNormalCrossings C) (A : Finset (Fin C.r)) (B : Finset (Fin C.c)) : ∃ ξ ∈ spec R,
      closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' A ∪ C.y '' B) ∧ (∀ i, i ∉ A → IsUnitIn ξ (C.e i)) ∧
      (∀ l, l ∉ B → IsUnitIn ξ (C.y l)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
        Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K' := by
  have hB := subalgebraSpec_properties k
  obtain ⟨hloc, -, -, hNoeth, hfr, -, hEssFiniteType⟩ := hB.pt hR
  haveI : IsLocalRing R := hB.loc_iff.1 hloc
  haveI : IsNoetherianRing R := hNoeth
  have hKn : ∃ n : ℕ, Algebra.trdeg k K = n := by
    haveI := hEssFiniteType
    haveI := hfr
    haveI : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
    haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
    exact Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast
  obtain ⟨n, hn⟩ := hKn
  have hspan := span_range_parameterCoords_eq_maximalIdeal C hC
  have hdim := ringKrullDim_eq_numMonomials_add_numFreeParams hDP C hR
  set S := faceIndices A B with hS
  set p := Ideal.span (parameterCoords C hC '' (S : Set (Fin (C.r + C.c)))) with hpdef
  haveI hp : p.IsPrime := isPrime_span_image hspan hdim S
  have hle : R ≤ localizationAt R p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hU : ∀ a : R, IsUnitIn (localizationAt R p) (a : K) ↔ a ∉ p := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hp
  refine ⟨localizationAt R p, ⟨p, hp, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [← image_parameterCoords_faceIndices C hC A B, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.spanIn_image_coe]
    ext f
    constructor
    · rintro ⟨hf, hξ⟩
      obtain ⟨-, hnu⟩ := hξ hle
      refine ⟨⟨f, hf⟩, ?_, rfl⟩
      by_contra h
      exact hnu ((hU ⟨f, hf⟩).2 h)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, fun _ => ⟨hle x.2, fun h => (hU x).1 h hx⟩⟩
  · intro i hi
    have h1 := (hU (parameterCoords C hC (Fin.castAdd C.c i))).2
      (notMem_span_image_of_notMem hspan hdim S _ (by rw [hS, castAdd_mem_faceIndices_iff]; exact hi))
    simpa [parameterCoords, Fin.append_left] using h1
  · intro l hl
    have h1 := (hU (parameterCoords C hC (Fin.natAdd C.r l))).2
      (notMem_span_image_of_notMem hspan hdim S _ (by rw [hS, natAdd_mem_faceIndices_iff]; exact hl))
    simpa [parameterCoords, Fin.append_right] using h1
  · intro K' _ _ ρ hρ
    have hξpt : IsPoint (localizationAt R p) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion.isPoint_localizationAt hR p
    haveI : IsLocalRing (localizationAt R p) := hB.loc_iff.1 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_localizationAt hp)
    obtain ⟨h, d, hdξ, htr, hsum⟩ := hDP K (localizationAt R p) n hξpt hn
    letI : Algebra R (localizationAt R p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime (localizationAt R p) p := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalization_atPrime_localizationAt hp hle
    have hh : ringKrullDim (localizationAt R p) = (S.card : ℕ) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (localizationAt R p), height_span_image_eq_card hspan hdim S]
      rfl
    rw [hdξ] at hh
    have hh' : h = A.card + B.card := by
      rw [← card_faceIndices A B]; exact_mod_cast hh
    have htr' : Algebra.trdeg k K' = d := by
      rw [← (Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut.residueFieldEquiv hB hρ).trdeg_eq, htr]
    rw [hn, htr', ← hh', ← Nat.cast_add, hsum]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
