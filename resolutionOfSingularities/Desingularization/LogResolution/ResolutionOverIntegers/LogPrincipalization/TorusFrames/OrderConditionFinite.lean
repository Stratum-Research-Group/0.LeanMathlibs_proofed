import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace PositiveOrthantParameters

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnit_of_isUnitIn {R : Subalgebra Λ K} {c : R} (h : IsUnitIn R (c : K)) : IsUnit c := by
  refine IsUnit.of_mul_eq_one (⟨_, h.2.2⟩ : R) ?_
  apply Subtype.ext
  show (c : K) * (c : K)⁻¹ = 1
  exact mul_inv_cancel₀ h.2.1

theorem exists_isPositiveOrthant_mem_parameters_of_not_mem_span {R : Subalgebra Λ K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsPositiveOrthant C) {f : K}
    (hf : f ∈ nonUnitsIn R)
    (hn : f ∉ spanIn R ({g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪
      {g | ∃ h ∈ nonUnitsIn R, ∃ h' ∈ nonUnitsIn R, g = h * h'})) :
    ∃ L : LogCoordinates R πR, IsPositiveOrthant L ∧ f ∈ Set.range L.y := by
  classical
  have hmaxl := C.maxl
  set Mon : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = ((∏ i, C.e i ^ a i : Kˣ) : K)} with hMon
  have hyN : ∀ j, C.y j ∈ nonUnitsIn R := fun j => by
    rw [hmaxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hfs : f ∈ Submodule.span R (Mon ∪ Set.range C.y) := by
    have h := hf; rw [hmaxl] at h; exact h
  rw [Submodule.span_union, Submodule.mem_sup] at hfs
  obtain ⟨β, hβ, γ, hγ, hfe⟩ := hfs
  rw [Submodule.mem_span_range_iff_exists_fun] at hγ
  obtain ⟨c, rfl⟩ := hγ
  have hsm : ∀ j, c j • C.y j = (c j : K) * C.y j := fun j => rfl
  obtain ⟨j0, hj0⟩ : ∃ j0, IsUnit (c j0) := by
    by_contra hall
    push Not at hall
    apply hn
    rw [← hfe]
    refine Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left hβ) ?_
    refine Submodule.sum_mem _ (fun j _ => ?_)
    refine Submodule.subset_span (Or.inr ⟨(c j : K), ⟨(c j).2, fun hu => hall j (isUnit_of_isUnitIn hu)⟩,
      C.y j, hyN j, hsm j⟩)
  set y' := Function.update C.y j0 f with hy'
  have hS : Submodule.span R (Mon ∪ Set.range C.y) = Submodule.span R (Mon ∪ Set.range y') := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro g (hg | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Or.inl hg)
      · by_cases hj : j = j0
        · subst hj
          have hsum := Finset.add_sum_erase Finset.univ (fun i => c i • C.y i) (Finset.mem_univ j)
          have hcy : c j • C.y j = f - β - ∑ i ∈ Finset.univ.erase j, c i • C.y i := by
            rw [← hfe, ← hsum]; abel
          have hmem : c j • C.y j ∈ Submodule.span R (Mon ∪ Set.range y') := by
            rw [hcy]
            refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
            · exact Submodule.subset_span (Or.inr ⟨j, by simp [hy']⟩)
            · exact Submodule.span_mono Set.subset_union_left hβ
            · refine Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ ?_)
              have hij : i ≠ j := Finset.ne_of_mem_erase hi
              exact Submodule.subset_span (Or.inr ⟨i, by simp [hy', hij]⟩)
          have h2 := Submodule.smul_mem _ (↑hj0.unit⁻¹ : R) hmem
          rwa [smul_smul, IsUnit.val_inv_mul, one_smul] at h2
        · exact Submodule.subset_span (Or.inr ⟨j, by simp [hy', hj]⟩)
    · rw [Submodule.span_le]
      rintro g (hg | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Or.inl hg)
      · by_cases hj : j = j0
        · subst hj
          have h := hf; rw [hmaxl] at h
          rw [hy', Function.update_self]; exact h
        · have h := hyN j; rw [hmaxl] at h
          rw [hy', Function.update_of_ne hj]; exact h
  refine ⟨{ C with y := y', yR := ?_, maxl := ?_ }, hC, ⟨j0, by simp [hy']⟩⟩
  · intro i
    by_cases hi : i = j0
    · subst hi; simpa [hy'] using hf.1
    · simpa [hy', hi] using C.yR i
  · show nonUnitsIn R = (Submodule.span R (Mon ∪ Set.range y') : Set K)
    rw [← hS]; exact hmaxl

end

end PositiveOrthantParameters

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
