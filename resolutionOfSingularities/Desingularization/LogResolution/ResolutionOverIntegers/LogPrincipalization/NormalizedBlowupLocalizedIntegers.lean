import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModelNormalizedBlowup
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_isNormalizedBlowup_of_integrallyClosed [IsNoetherianRing k] (hNF : NormalizationFinite k) (J : S.IdealSheafData) (hJ : J ≠ ⊥)
    (hic : ∀ x, IsIntegrallyClosed (M.point x)) :
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (ν : W ⟶ S),
      IsNormalizedBlowup ν J ∧ IsFunctionFieldCompatible M M' ν ∧ M'.pointSpace = normalizedBlowup M.pointSpace (M.idealOfSheaf J) ∧
      ∀ w, Dominates (M'.point w) (M.point (ν.base w)) := by
  have hDU := dominatesUniquePoint k
  have hPL := pointIsLocal k
  obtain ⟨S1, h1, M1, b, hb, hcb, hsp1, hd1, heq1, hiso1⟩ := exists_isBlowupAlongIdealSheaf_functionFieldModel M J hJ
  obtain ⟨W, hW, M', c, hfin, hcc, hsp2, hd2, hic2, -, hiso2⟩ := exists_isFinite_normalization_functionFieldModel M1 hNF
  refine ⟨W, hW, M', c ≫ b, ⟨?_, S1, b, c, hb, rfl, hfin, ?_⟩,
    compatibleComp k K S S1 W M M1 M' b c hcb hcc, ?_,
    fun w => GermGenerators.dominates_trans (hd1 (c.base w)) (hd2 w)⟩
  · intro w
    exact ⟨inferInstance, ((stalkRegularIffPointRegular k) K W M' w).2.2 (hic2 w)⟩
  · let U : S.Opens := ⟨(J.support : Set S)ᶜ, J.support.isClosed.isOpen_compl⟩
    have hU : ∀ x ∈ U, (1 : K) ∈ M.idealOfSheaf J (M.point x) := fun x hx => GermGenerators.one_mem_idealOfSheaf_of_not_mem_support M hx
    have hI1 : IsIso (b ∣_ U) := hiso1 U hU
    have hgU : genericPoint S ∈ U := DominatingMorphisms.genericPoint_not_mem_support hJ
    obtain ⟨x1, hx1, -⟩ := DominatingMorphisms.exists_mem_preimage_base_eq b U (genericPoint S) hgU
    let V : S1.Opens := b ⁻¹ᵁ U
    have hV : ∀ x' ∈ V, IsIntegrallyClosed (M1.point x') := fun x' hx' => by
      rw [heq1 x' (hU _ hx')]; exact hic _
    have hI2 : IsIso (c ∣_ V) := hiso2 V hV
    obtain ⟨w1, hw1, -⟩ := DominatingMorphisms.exists_mem_preimage_base_eq c V x1 hx1
    exact ⟨V, V.isOpen.dense ⟨x1, hx1⟩, (c ⁻¹ᵁ V).isOpen.dense ⟨w1, hw1⟩, hI2⟩
  · have hloc : ∀ R ∈ M.pointSpace, R ∈ spec R := by
      rintro _ ⟨x, rfl⟩; exact hPL K S M x
    have hspan : ∀ R ∈ M.pointSpace, ∃ T ⊆ (R : Set K), M.idealOfSheaf J R = spanIn R T := by
      rintro _ ⟨x, rfl⟩
      exact ⟨GermGenerators.germGenerators M J x, GermGenerators.germGenerators_subset_point M J x,
        GermGenerators.idealOfSheaf_point_eq_spanIn_germGenerators M (fun a b h => GermGenerators.eq_of_point_eq M hPL hDU h) J x⟩
    rw [hsp2, hsp1, normalizedBlowupEqNormalizationBlowup k K M.pointSpace (M.idealOfSheaf J) hloc hspan]
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
