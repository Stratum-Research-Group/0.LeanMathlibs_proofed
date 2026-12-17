import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem exists_int_coeffs_of_mem_intSpan {r : ℕ} {S : Finset (RatVec r)} {x : RatVec r} (hx : x ∈ intSpan S) :
    ∃ n : RatVec r → ℤ, x = ∑ v ∈ S, (n v : ℚ) • v := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem v hv =>
    refine ⟨fun w => if w = v then 1 else 0, ?_⟩
    rw [sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_coe.1 hv) h
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hy
    refine ⟨n + k, ?_⟩
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp [add_smul]
  | neg x _ hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨-n, ?_⟩
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro v _
    simp [neg_smul]

theorem eq_of_mem_halfOpenBox_of_sub_mem_intSpan {r : ℕ} {S : Finset (RatVec r)} (hS : IsLinearIndep S) {q q' : RatVec r}
    (hq : q ∈ halfOpenBox S) (hq' : q' ∈ halfOpenBox S) (hz : q - q' ∈ intSpan S) : q = q' := by
  classical
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨a', ha', rfl⟩ := hq'
  obtain ⟨n, hn⟩ := exists_int_coeffs_of_mem_intSpan hz
  have h0 : ∑ v ∈ S, (a v - a' v - n v) • v = 0 := by
    have : ∑ v ∈ S, (a v - a' v - n v) • v =
        (∑ v ∈ S, a v • v - ∑ v ∈ S, a' v • v) - ∑ v ∈ S, (n v : ℚ) • v := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro v _
      simp [sub_smul]
    rw [this, ← hn, sub_self]
  have hind := linearIndepOn_finset_iff.1 hS (fun v => a v - a' v - n v) (by simpa using h0)
  apply sum_congr rfl
  intro v hv
  have h1 : a v - a' v = n v := by have := hind v hv; linarith
  have h2 : (n v : ℚ) < 1 := by linarith [(ha v).2, (ha' v).1]
  have h3 : (-1 : ℚ) < n v := by linarith [(ha v).1, (ha' v).2]
  have h4 : n v < 1 := by exact_mod_cast h2
  have h5 : -1 < n v := by exact_mod_cast h3
  have h6 : n v = 0 := by omega
  have : a v = a' v := by rw [h6] at h1; simpa [sub_eq_zero] using h1
  rw [this]

theorem existsUniqueBoxRepresentative : ExistsUniqueBoxRepresentative := by
  intro r S p hS hp
  classical
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset.1 hp
  have hce : ∑ v ∈ S, c v • v = p := hc.2
  set q := ∑ v ∈ S, Int.fract (c v) • v with hqd
  have hqbox : q ∈ halfOpenBox S :=
    ⟨fun v => Int.fract (c v), fun v => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
  have hpq : p - q ∈ intSpan S := by
    have : p - q = ∑ v ∈ S, ((⌊c v⌋ : ℤ) : ℚ) • v := by
      rw [← hce, hqd, ← sum_sub_distrib]
      apply sum_congr rfl
      intro v _
      rw [← sub_smul, Int.self_sub_fract]
    rw [this]
    refine AddSubgroup.sum_mem _ fun v hv => ?_
    rw [Int.cast_smul_eq_zsmul ℚ]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (mem_coe.2 hv)) _
  refine ⟨q, ⟨hqbox, hpq⟩, ?_⟩
  rintro q' ⟨hq'box, hpq'⟩
  apply eq_of_mem_halfOpenBox_of_sub_mem_intSpan hS hq'box hqbox
  have : q' - q = (p - q) - (p - q') := by abel
  rw [this]
  exact AddSubgroup.sub_mem _ hpq hpq'

end Desingularization.SemistableReduction.RationalConeComplexes
