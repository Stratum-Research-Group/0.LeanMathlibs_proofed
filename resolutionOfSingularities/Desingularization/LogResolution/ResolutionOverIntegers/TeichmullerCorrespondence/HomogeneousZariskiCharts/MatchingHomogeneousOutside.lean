import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartCoordinateWeights
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradedLiftMixedLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LogCoordinateMatching
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductChartLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExistsHomogeneousOutside
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalEquationCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}

theorem exists_isHomogeneousOutside_forall_mem_adjoinInverse {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) (hA : G.IsHomogeneous A)
    {ι : Type*} [Fintype ι] (y : ι → K) (hy : ∀ i, (∃ d, y i ∈ G.pc d) ∧ y i ∈ localizationAt A P) :
    ∃ s, HomogeneousOutside.IsHomogeneousOutside G A P s ∧ ∀ i, y i ∈ adjoinInverse A s := by
  classical
  obtain ⟨s, hs, hT⟩ := HomogeneousOutside.exists_isHomogeneousOutside_forall_mem_finset hP (Finset.univ.image y) (fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨⟨d, hd⟩, hm⟩ := hy i
    exact HomogeneousOutside.exists_isHomogeneousOutside_of_mem_piece hP hA hd hm)
  exact ⟨s, hs, fun i => hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

theorem isHomogeneousOutside_mul {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {s t : K}
    (hs : HomogeneousOutside.IsHomogeneousOutside G A P s) (ht : HomogeneousOutside.IsHomogeneousOutside G A P t) :
    HomogeneousOutside.IsHomogeneousOutside G A P (s * t) ∧ adjoinInverse A s ≤ adjoinInverse A (s * t) ∧ adjoinInverse A t ≤ adjoinInverse A (s * t) :=
  ⟨hs.mul hP ht, HomogeneousOutside.adjoinInverse_le_adjoinInverse_mul_of_mem_right ht.1 (mul_ne_zero hs.ne_zero ht.ne_zero), HomogeneousOutside.adjoinInverse_le_adjoinInverse_mul_of_mem_left hs.1 (mul_ne_zero hs.ne_zero ht.ne_zero)⟩

theorem spec_adjoinInverse_subset_spec [FaithfulSMul Λ K] {A C : Subalgebra Λ K} {s : K} (hs : s ∈ A) (hs0 : s ≠ 0) (hAC : A ≤ C)
    (hC : C ≤ adjoinInverse A s) : spec (adjoinInverse A s) ⊆ spec C := by
  intro R hR
  obtain ⟨hRA, -⟩ := ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hs hs0 hR
  obtain ⟨P', hP', rfl⟩ := hRA
  exact HomogeneousOutside.localizationAt_mem_spec_of_le hP' hAC (hC.trans (le_of_mem_spec hR))

theorem spanIn_singleton_ne_nonUnitsIn {R E : Subalgebra Λ K} {y : K} (hy : IsUnitIn R y)
    (h : spanIn R {y} = {f | f ∈ R ∧ f ∈ nonUnitsIn E}) : False := by
  have h1 : (1 : K) ∈ spanIn R {y} := by
    refine Submodule.mem_span_singleton.2 ⟨⟨y⁻¹, hy.2.2⟩, ?_⟩
    rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hy.2.1
  rw [h] at h1
  exact h1.2.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
