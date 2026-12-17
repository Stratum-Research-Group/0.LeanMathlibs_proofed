import Desingularization.LogResolution.StableChartRefinement.CorankZeroToricRefinement
import Desingularization.LogResolution.StableChartRefinement.CastChart
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartCorankInduction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts
namespace PushedRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_isAffineModel_hasMonomialDenominators_of_monomials {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A) {m : ℕ}
    (B : Fin m → Subalgebra k Ω) (hB : ∀ l, IsAffineModel κg (normValuation Ω) K (B l)) :
    ∃ (A' : Subalgebra k Ω) (P : Finset Ω), IsAffineModel κg (normValuation Ω) K A' ∧ A ≤ A' ∧ (∀ l, B l ≤ A') ∧
      (∀ x ∈ P, x ∈ K ∧ x ≠ 0) ∧ ∀ {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L), C.HasMonomialDenominators A' →
        (∀ x ∈ P, C.IsMonomial x) → C.HasMonomialDenominators A ∧ ∀ l, C.HasMonomialDenominators (B l) := by
  classical
  choose sB hsB using fun l => (hB l).1.2.2
  obtain ⟨sA, hsA⟩ := hA.1.2.2
  set G : Finset Ω := sA ∪ Finset.univ.biUnion sB with hGdef
  have hAG : A ≤ Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω)) := by
    rw [hsA]
    exact Algebra.adjoin_mono (Set.union_subset_union_right _ fun x hx =>
      Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx)))
  have hBLeAdjoin : ∀ l, B l ≤ Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω)) := fun l => by
    rw [hsB l]
    exact Algebra.adjoin_mono (Set.union_subset_union_right _ fun x hx => Finset.mem_coe.2
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_coe.1 hx⟩)))
  have hGK : ∀ x ∈ G, x ∈ K ∧ normValuation Ω x ≤ 1 := by
    intro x hx
    rw [hGdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨l, -, hx⟩
    · have h' : x ∈ A := by rw [hsA]; exact Algebra.subset_adjoin (Set.mem_union_right _ hx)
      exact ⟨StabilizingChartTheoremCorankZero.mem_of_isAffineModel hA h', hA.2.1 x h'⟩
    · have h' : x ∈ B l := by rw [hsB l]; exact Algebra.subset_adjoin (Set.mem_union_right _ hx)
      exact ⟨StabilizingChartTheoremCorankZero.mem_of_isAffineModel (hB l) h', (hB l).2.1 x h'⟩
  have hA' := StabilizingChartTheoremCorankZero.isAffineModel_adjoin hA G hGK hAG
  choose cA hcA using fun x : G => StabilizingChartTheoremCorankZero.exists_ne_zero_mul_mem_of_isAffineModel hA (hGK x.1 x.2).1
  choose cB hcB using fun (l : Fin m) (x : G) => StabilizingChartTheoremCorankZero.exists_ne_zero_mul_mem_of_isAffineModel (hB l) (hGK x.1 x.2).1
  set P : Finset Ω := Finset.univ.image cA ∪ Finset.univ.biUnion (fun l => Finset.univ.image (cB l)) with hPdef
  have hcAK : ∀ x, cA x ∈ K := fun x => StabilizingChartTheoremCorankZero.mem_of_isAffineModel hA (hcA x).1
  have hcBK : ∀ l x, cB l x ∈ K := fun l x => StabilizingChartTheoremCorankZero.mem_of_isAffineModel (hB l) (hcB l x).1
  refine ⟨Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω)), P, hA', hAG, hBLeAdjoin, ?_, ?_⟩
  · intro x hx
    rw [hPdef, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hx
    rcases hx with ⟨y, -, rfl⟩ | ⟨l, -, hl⟩
    · exact ⟨hcAK y, (hcA y).2.1⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨hcBK l y, (hcB l y).2.1⟩
  · intro L C hD hP
    have mA : ∀ y, cA y ∈ P := fun y => by
      rw [hPdef]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have mB : ∀ l y, cB l y ∈ P := fun l y => by
      rw [hPdef]; exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    refine ⟨StabilizingChartTheoremCorankZero.hasMonomialDenominators_of_adjoin _ hD (hAG.trans hD.1) fun x hx => ?_, fun l => ?_⟩
    · rcases hx with hx | hx
      · exact ⟨1, A.one_mem, C.isMonomial_one, by rw [mul_one]; exact hA.1.1 x hx⟩
      · exact ⟨cA ⟨x, hx⟩, (hcA ⟨x, hx⟩).1, hP _ (mA _), (hcA ⟨x, hx⟩).2.2⟩
    · refine StabilizingChartTheoremCorankZero.hasMonomialDenominators_of_adjoin _ hD ((hBLeAdjoin l).trans hD.1) fun x hx => ?_
      rcases hx with hx | hx
      · exact ⟨1, (B l).one_mem, C.isMonomial_one, by rw [mul_one]; exact (hB l).1.1 x hx⟩
      · exact ⟨cB l ⟨x, hx⟩, (hcB l ⟨x, hx⟩).1, hP _ (mB l _), (hcB l ⟨x, hx⟩).2.2⟩

theorem hasMonomialDenominators_sup_trans {K K' : IntermediateField k Ω} (C₂ : ValuationChart (normValuation Ω) K) (R₀ : ValuationChart (normValuation Ω) K')
    {A₂ B D : Subalgebra k Ω} (h0 : R₀.HasMonomialDenominators (A₂ ⊔ D)) (hA₂ : A₂ ≤ C₂.R) (h2 : C₂.HasMonomialDenominators B)
    (hmono : ∀ x, C₂.IsMonomial x → R₀.IsMonomial x) (hBR : B ≤ R₀.R) : R₀.HasMonomialDenominators (B ⊔ D) := by
  have hsup : B ⊔ D ≤ R₀.R := sup_le hBR (le_sup_right.trans h0.1)
  obtain ⟨Dd, -, hDd⟩ := ValuationChart.exists_subalgebra_hasMonomialDenIn R₀ (B ⊔ D)
  have hle : A₂ ⊔ D ≤ Dd := sup_le (fun g hg => by
      obtain ⟨c, hc, hcm, hgc⟩ := h2.2 g (hA₂ hg)
      exact (hDd g).2 ⟨c, (le_sup_left : B ≤ B ⊔ D) hc, hmono c hcm, (le_sup_left : B ≤ B ⊔ D) hgc⟩)
    (fun g hg => (hDd g).2 (ValuationChart.HasMonomialDenIn.of_mem ((le_sup_right : D ≤ B ⊔ D) hg)))
  exact ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn h0 hsup fun g hg => (hDd g).1 (hle hg)

end PushedRefinement
end Desingularization.LogResolution.PushedBall
