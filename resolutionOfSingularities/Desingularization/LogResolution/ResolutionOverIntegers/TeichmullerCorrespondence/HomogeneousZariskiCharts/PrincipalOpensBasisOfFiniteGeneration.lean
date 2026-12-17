import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseOfSpecSubset
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem exists_not_mem_forall_mem_adjoinInverse {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) (T : Finset K)
    (hT : ∀ x ∈ T, x ∈ localizationAt A P) : ∃ (g : K) (hg : g ∈ A), (⟨g, hg⟩ : A) ∉ P ∧ ∀ x ∈ T, x ∈ adjoinInverse A g := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩
  | insert x T _ ih =>
    obtain ⟨s, hsA, hsP, hTs⟩ := ih fun y hy => hT y (Finset.mem_insert_of_mem hy)
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hP).1 (hT x (Finset.mem_insert_self _ _))
    have hst : s * b ≠ 0 := mul_ne_zero (coe_ne_zero_of_not_mem hsP) (coe_ne_zero_of_not_mem hb)
    refine ⟨s * b, mul_mem hsA b.2, fun h => ?_, fun y hy => ?_⟩
    · have hmul : (⟨s * b, mul_mem hsA b.2⟩ : A) = ⟨s, hsA⟩ * b := rfl
      rw [hmul] at h
      exact (hP.mem_or_mem h).elim hsP hb
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · apply adjoinInverse_le_adjoinInverse_mul_of_mem_left hsA hst
        rw [e, div_eq_mul_inv]
        exact mul_mem (le_adjoinInverse A _ a.2) (inv_mem_adjoinInverse A _)
      · exact adjoinInverse_le_adjoinInverse_mul_of_mem_right b.2 hst (hTs y hy)

theorem exists_not_mem_le_adjoinInverse_of_fg {A B : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) (hB : B.FG) (hBR : B ≤ localizationAt A P) :
    ∃ (g : K) (hg : g ∈ A), (⟨g, hg⟩ : A) ∉ P ∧ B ≤ adjoinInverse A g := by
  obtain ⟨T, hT⟩ := hB
  obtain ⟨g, hg, hgP, hTs⟩ := exists_not_mem_forall_mem_adjoinInverse hP T fun x hx => hBR (hT ▸ Algebra.subset_adjoin hx)
  exact ⟨g, hg, hgP, hT ▸ Algebra.adjoin_le fun x hx => hTs x hx⟩

end

theorem localizationAwayIsChart (Λ : Type u) [CommRing Λ] : LocalizationAwayIsChart Λ := by
  intro K _ _ n G AA g hA hg h0
  exact ⟨isNormalAffineChart_adjoinInverse hA hg h0, spec_adjoinInverse hg h0, fun hI ⟨_, hl⟩ => isHomogeneous_adjoinInverse G hg h0 hI hl⟩

theorem principalOpensFormBasis (Λ : Type u) [CommRing Λ] : PrincipalOpensFormBasis Λ := by
  intro K _ _ AA O' R hA hO hR
  obtain ⟨B, hBc, hRB, hBO⟩ := hO.2 R hR
  have hAB : AA ≤ B := ProductStructureOfCharts.le_of_spec_subset (hBO.trans hO.1)
  obtain ⟨P, hP, rfl⟩ := hO.1 hR
  obtain ⟨g, hgA, hgP, hBg⟩ := exists_not_mem_le_adjoinInverse_of_fg hP hBc.1 (le_of_mem_spec hRB)
  have hg0 : g ≠ 0 := coe_ne_zero_of_not_mem hgP
  refine ⟨g, hgA, hg0, inv_mem_localizationAt hgP, ?_⟩
  have heq : adjoinInverse AA g = adjoinInverse B g :=
    le_antisymm (adjoinInverse_le (hAB.trans (le_adjoinInverse B g)) (inv_mem_adjoinInverse B g))
      (adjoinInverse_le hBg (inv_mem_adjoinInverse AA g))
  intro R' hR'
  rw [heq] at hR'
  exact hBO (mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse (hAB hgA) hg0 hR').1

theorem hasHomogeneousPrincipalNeighbourhoods (Λ : Type u) [CommRing Λ] : HasHomogeneousPrincipalNeighbourhoods Λ := by
  intro K _ _ n G AA A' R _ hAi hA'c hA'i hsub hR
  have hA'R := le_of_mem_spec hR
  obtain ⟨P, hP, rfl⟩ := hsub hR
  obtain ⟨s, hs, hle⟩ := exists_isHomogeneousOutside_le_adjoinInverse hP hAi hA'c hA'i hA'R
  obtain ⟨l, hl⟩ := hs.2.2
  exact ⟨s, l, hs.1, hl, hs.ne_zero, hs.inv_mem_localizationAt, fun x hx => hle hx⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods
