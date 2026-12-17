import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm

universe u

variable (k : Type u) [CommRing k]

namespace HomogeneousDecomposition

variable {k} {L : Type u} [Field L] [Algebra k L] {j : ℕ}

theorem exists_finsupp_sum_eq_of_isHomogeneous (G : TorusGrading k L j) (B : Subalgebra k L) (hInv : G.IsHomogeneous B) (b : B) :
    ∃ f : (Fin j → ℤ) →₀ L, (∀ i, f i ∈ G.pc i ∧ f i ∈ B) ∧ (f.sum fun _ x => x) = b := by
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hInv b.2)
  exact ⟨f, fun i => ⟨(Submodule.mem_inf.1 (hf i)).1, (Submodule.mem_inf.1 (hf i)).2⟩, hs⟩

end HomogeneousDecomposition

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousDecomposition in
theorem homogeneousLocalizationFraction : HomogeneousLocalizationFraction k := by
  intro L _ _ j G B P hP hInv h hh l' hl'
  classical
  obtain ⟨b1, b2, hb2, hbe⟩ := (mem_localizationAt_iff hP).1 hh
  obtain ⟨f1, hf1, hs1⟩ := exists_finsupp_sum_eq_of_isHomogeneous G B hInv b1
  obtain ⟨f2, hf2, hs2⟩ := exists_finsupp_sum_eq_of_isHomogeneous G B hInv b2
  have hb2ne : (b2 : L) ≠ 0 := coe_ne_zero_of_not_mem hb2
  have key : ∀ e, f2 e * h ∈ B := by
    intro e
    by_cases he : e ∈ f2.support
    swap
    · rw [Finsupp.notMem_support_iff.1 he, zero_mul]; exact B.zero_mem
    have hx : ∀ d ∈ f2.support.image (· + l') ∪ f1.support, f2 (d - l') * h - f1 d ∈ G.pc (id d) :=
      fun d _ => Submodule.sub_mem _ (by simpa using G.mul _ _ _ _ (hf2 (d - l')).1 hl') (hf1 d).1
    have hs : ∑ d ∈ f2.support.image (· + l') ∪ f1.support, (f2 (d - l') * h - f1 d) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have e1 : ∑ d ∈ f2.support.image (· + l') ∪ f1.support, f2 (d - l') = b2 := by
        rw [← Finset.sum_subset Finset.subset_union_left (fun d _ hd => ?_)]
        · rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
          simpa [Finsupp.sum] using hs2
        · by_contra hne
          exact hd (Finset.mem_image.2 ⟨d - l', Finsupp.mem_support_iff.2 hne, sub_add_cancel d l'⟩)
      have e2 : ∑ d ∈ f2.support.image (· + l') ∪ f1.support, f1 d = b1 := by
        rw [← Finset.sum_subset Finset.subset_union_right (fun d _ hd => Finsupp.notMem_support_iff.1 hd)]
        exact hs1
      rw [e1, e2, hbe]; field_simp; ring
    have h0 := eq_zero_of_sum_eq_zero_of_mem_piece G _ id Function.injective_id _ hx hs (e + l')
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    rw [add_sub_cancel_right, sub_eq_zero] at h0
    rw [h0]; exact (hf1 _).2
  have hex : ∃ e, ∃ he : f2 e ∈ B, (⟨f2 e, he⟩ : B) ∉ P := by
    by_contra hno
    push Not at hno
    apply hb2
    have hb : b2 = ∑ e ∈ f2.support, (⟨f2 e, (hf2 e).2⟩ : B) := Subtype.ext (by
      rw [← hs2]; simp [Finsupp.sum])
    rw [hb]; exact Ideal.sum_mem _ fun e _ => hno e _
  obtain ⟨e, he, ht⟩ := hex
  have hte : f2 e ≠ 0 := coe_ne_zero_of_not_mem ht
  refine ⟨f2 e * h, key e, ⟨f2 e, he⟩, ht, e, ?_, (hf2 e).1, ?_⟩
  · rw [add_comm]; exact G.mul _ _ _ _ (hf2 e).1 hl'
  · show h = f2 e * h / f2 e
    field_simp

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
