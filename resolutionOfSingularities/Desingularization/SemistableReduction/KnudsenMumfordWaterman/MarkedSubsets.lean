import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntegerSpan

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem mem_halfOpenBox_and_mem_intSpan_of_subset {r : ℕ} {ω ω₀ : Finset (RatVec r)} (hind : IsLinearIndep ω) (hsub : ω₀ ⊆ ω) {m m' : RatVec r}
    (hm : m ∈ halfOpenBox ω) (hm' : m' ∈ finiteCone ω₀) (hd : m' - m ∈ intSpan ω) :
    m ∈ halfOpenBox ω₀ ∧ m' - m ∈ intSpan ω₀ := by
  obtain ⟨k, hk⟩ := exists_int_coeffs_sum_eq_of_mem_intSpan hd
  obtain ⟨θ, hθ, rfl⟩ := hm
  obtain ⟨c, -, rfl⟩ := hm'
  have hc : ∑ v ∈ ω₀, c v • v = ∑ v ∈ ω, (if v ∈ ω₀ then c v else 0) • v := by
    rw [← Finset.sum_subset hsub (fun v _ hv => by simp [hv])]
    exact Finset.sum_congr rfl (fun v hv => by simp [hv])
  have hz : ∀ v ∈ ω, (if v ∈ ω₀ then c v else 0) - θ v - (k v : ℚ) = 0 := by
    apply eq_zero_of_sum_smul_eq_zero hind
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hc, ← hk, sub_self]
  have hθ0 : ∀ v ∈ ω, v ∉ ω₀ → θ v = 0 ∧ k v = 0 := by
    intro v hv hv0
    have h := hz v hv
    rw [if_neg hv0] at h
    have h1 : θ v = -(k v : ℚ) := by linarith
    have h2 : (0 : ℚ) ≤ -(k v : ℚ) := h1 ▸ (hθ v).1
    have h3 : -(k v : ℚ) < 1 := h1 ▸ (hθ v).2
    have h4 : k v = 0 := by
      have : (0 : ℤ) ≤ -k v := by exact_mod_cast h2
      have : -k v < 1 := by exact_mod_cast h3
      omega
    exact ⟨by rw [h1, h4]; simp, h4⟩
  refine ⟨⟨θ, hθ, ?_⟩, ?_⟩
  · exact (Finset.sum_subset hsub (fun v hv hv0 => by rw [(hθ0 v hv hv0).1, zero_smul])).symm
  · rw [hk, ← Finset.sum_subset hsub (fun v hv hv0 => by rw [(hθ0 v hv hv0).2]; simp)]
    exact sum_smul_mem_intSpan ω₀ (fun v => (k v : ℚ)) (fun v _ => ⟨k v, rfl⟩)

open Classical in
theorem not_marks_iff_markedPointOf_eq_zero {n : ℕ} {r : Fin n → ℕ} {X : RationalConeComplex n r} {s : WeightedPointConfig n r} {M : CellFamily n r}
    (hM : IsCompatibleBoxSelection X s M) (i : Fin n) (ρ : Finset (RatVec (r i))) :
    ¬ Marks M i ρ ↔ markedPointOf M i ρ = 0 := by
  unfold markedPointOf Marks
  constructor
  · intro h
    rw [dif_neg h]
  · intro h hm
    rw [dif_pos hm] at h
    exact (hM.mem i _ hm.some_mem.1).2.2 h

theorem isSimplex_and_not_marks_of_subset (hMarkedPointOfSubset : MarkedPointOfSubset) {n : ℕ} {r : Fin n → ℕ} {X : RationalConeComplex n r} {s : WeightedPointConfig n r} {M : CellFamily n r}
    (hX : X.IsAdmissible) (hs : s.IsAdapted X) (hsimp : s.IsSimplicial) (hM : IsCompatibleBoxSelection X s M) {i : Fin n}
    {ω ω₀ : Finset (RatVec (r i))} (hω : s.IsSimplex i ω) (hfree : ¬ Marks M i ω) (hsub : ω₀ ⊆ ω) :
    s.IsSimplex i ω₀ ∧ ¬ Marks M i ω₀ := by
  obtain ⟨hωA, m, hm, hmS⟩ := hω
  have hω' : s.IsSimplex i ω := ⟨hωA, m, hm, hmS⟩
  refine ⟨⟨hsub.trans hωA, m, hm, fun a ha => hmS a (hsub ha)⟩, ?_⟩
  rw [not_marks_iff_markedPointOf_eq_zero hM]
  have h0 := (not_marks_iff_markedPointOf_eq_zero hM i ω).1 hfree
  obtain ⟨h1, h2⟩ := hMarkedPointOfSubset n r X s M hX hs hsimp hM i ω₀ ω hω' hsub
  by_cases hc : markedPointOf M i ω ∈ finiteCone ω₀
  · rw [h1 hc, h0]
  · exact h2 hc

end Desingularization.SemistableReduction.RationalConeComplexes
