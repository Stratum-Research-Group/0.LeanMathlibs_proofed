import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialGeneration
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.isHomogeneousIdeal_gradedCentre (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) := by
  intro f hf n h
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre, Ideal.mem_sInf] at hf ⊢
  intro P hP
  exact hP.2.1 f (hf hP) n h

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_generatedByMonomials : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreGeneratedByMonomials.{u} := by
  intro k _ K _ _ r R _ π s hR
  classical
  have hZ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.isHomogeneousIdeal_gradedCentre R π s
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) : (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s).FG)
  let T : Finset R := G.biUnion (fun x => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support.image
    (fun n => (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R)))
  have hmemT : ∀ y, y ∈ T ↔ ∃ x ∈ G, ∃ n ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support,
      (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R) = y := by
    intro y
    simp only [T, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨T.toList, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_toList, hmemT] at hy
    obtain ⟨x, -, n, hn, rfl⟩ := hy
    exact ⟨n, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n, Finsupp.mem_support_iff.1 hn, rfl⟩
  · apply le_antisymm
    · rw [← hG, Ideal.span_le]
      intro x hx
      have hx' : x = ∑ n ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R) := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum]
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components _
      rw [SetLike.mem_coe, hx']
      refine Ideal.sum_mem _ (fun n hn => Ideal.subset_span ?_)
      show _ ∈ T.toList
      rw [Finset.mem_toList, hmemT]
      exact ⟨x, hx, n, hn, rfl⟩
    · rw [Ideal.span_le]
      intro y hy
      have hy' : y ∈ T := Finset.mem_toList.1 hy
      rw [hmemT] at hy'
      obtain ⟨x, hx, n, -, rfl⟩ := hy'
      have hxZ : x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s := hG ▸ Ideal.subset_span hx
      exact hZ x hxZ n _

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialGeneration
