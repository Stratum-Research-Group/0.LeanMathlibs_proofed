import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.Derivations

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sum_eq_of_max {ι : Type*} (s : Finset ι) (f : ι → Ω) {i0 : ι} (hi0 : i0 ∈ s)
    (h : ∀ i ∈ s, i ≠ i0 → ‖f i‖ < ‖f i0‖) : ‖∑ i ∈ s, f i‖ = ‖f i0‖ := by
  classical
  rw [← Finset.add_sum_erase s f hi0]
  by_cases he : (s.erase i0).Nonempty
  · obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty he f
    have hj' : ‖f j‖ < ‖f i0‖ := h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have hlt : ‖∑ x ∈ s.erase i0, f x‖ < ‖f i0‖ := lt_of_le_of_lt hle hj'
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, add_zero]

theorem norm_sum_eq_max_of_distinct {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ‖f i‖ = ‖f j‖ → f i ≠ 0 → i = j) (i0 : ι) (hi0 : i0 ∈ s)
    (hmax : ∀ i ∈ s, ‖f i‖ ≤ ‖f i0‖) (hne : f i0 ≠ 0) : ‖∑ i ∈ s, f i‖ = ‖f i0‖ := by
  refine norm_sum_eq_of_max s f hi0 fun i hi hii0 => lt_of_le_of_ne (hmax i hi) fun heq => ?_
  exact hii0 (hd i0 hi0 i hi heq.symm hne).symm

theorem exists_ne_norm_eq_max_of_sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (h0 : ∑ i ∈ s, f i = 0) (hne : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i ≠ 0 ∧ ‖f i‖ = ‖f j‖ ∧ ∀ l ∈ s, ‖f l‖ ≤ ‖f i‖ := by
  classical
  obtain ⟨i1, hi1, _⟩ := hne
  obtain ⟨i, hi, himax⟩ := s.exists_max_image (fun l => ‖f l‖) ⟨i1, hi1⟩
  have hfi : f i ≠ 0 := by
    intro hz
    have := himax i1 hi1
    rw [hz, norm_zero] at this
    exact ‹f i1 ≠ 0› (norm_le_zero_iff.mp this)
  by_contra hcon
  push_neg at hcon
  have := norm_sum_eq_of_max s f hi fun l hl hli => lt_of_le_of_ne (himax l hl) fun heq => by
    obtain ⟨m, hm, hlt⟩ := hcon i hi l hl (Ne.symm hli) hfi heq.symm
    exact absurd (himax m hm) (not_le.mpr hlt)
  rw [h0, norm_zero] at this
  exact hfi (norm_eq_zero.mp this.symm)

end Foliation.Curves.Local.Derivations
