import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FarkasLemma
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality

open Classical

section
variable {n m : ℕ} (g : Fin m → Fin n → ℤ) (F : Set (Fin n → ℤ))
  (hFQ : F ⊆ AddSubmonoid.closure (Set.range g)) (h0 : (0 : Fin n → ℤ) ∈ F)
  (hface : ∀ a ∈ AddSubmonoid.closure (Set.range g), ∀ b ∈ AddSubmonoid.closure (Set.range g),
    a + b ∈ F ↔ a ∈ F ∧ b ∈ F)
include hFQ hface

omit hFQ hface in
lemma mem_closure_range_iff {q : Fin n → ℤ} : q ∈ AddSubmonoid.closure (Set.range g) ↔ ∃ a : Fin m → ℕ, q = ∑ i, a i • g i :=
  AddSubmonoid.mem_closure_range_iff_of_fintype

omit hFQ hface in
lemma mem_closure_range (i : Fin m) : g i ∈ AddSubmonoid.closure (Set.range g) :=
  AddSubmonoid.subset_closure (Set.mem_range_self i)

lemma add_mem_face {a b : Fin n → ℤ} (ha : a ∈ F) (hb : b ∈ F) : a + b ∈ F :=
  (hface a (hFQ ha) b (hFQ hb)).2 ⟨ha, hb⟩

include h0 in
lemma nsmul_mem_face {a : Fin n → ℤ} (ha : a ∈ F) (N : ℕ) : N • a ∈ F := by
  induction N with
  | zero => simpa using h0
  | succ k ih => rw [succ_nsmul]; exact add_mem_face g F hFQ hface ih ha

include h0 in
lemma sum_mem_face {ι : Type*} (s : Finset ι) (x : ι → Fin n → ℤ) (hx : ∀ i ∈ s, x i ∈ F) : ∑ i ∈ s, x i ∈ F :=
  Finset.sum_induction x (· ∈ F) (fun _ _ ha hb => add_mem_face g F hFQ hface ha hb) h0 hx

lemma mem_of_sum_nsmul_mem_of_ne_zero (a : Fin m → ℕ) (hq : ∑ i, a i • g i ∈ F) (i : Fin m) (hi : a i ≠ 0) : g i ∈ F := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hq
  have h1 := ((hface _ (AddSubmonoid.nsmul_mem _ (mem_closure_range g i) _) _
    (AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ (mem_closure_range g j) _)).1 hq).1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [hk, succ_nsmul'] at h1
  exact ((hface _ (mem_closure_range g i) _ (AddSubmonoid.nsmul_mem _ (mem_closure_range g i) _)).1 h1).1

include h0 in
lemma exists_ne_zero_not_mem_of_sum_nsmul_not_mem (a : Fin m → ℕ) (hq : ∑ i, a i • g i ∉ F) : ∃ i, a i ≠ 0 ∧ g i ∉ F := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  refine hq (sum_mem_face g F hFQ h0 hface _ _ fun i _ => ?_)
  by_cases hi : a i = 0
  · rw [hi, zero_smul]; exact h0
  · exact nsmul_mem_face g F hFQ h0 hface (hc i hi) _

end

noncomputable def faceConstraints {n m : ℕ} (g : Fin m → Fin n → ℤ) (F : Set (Fin n → ℤ)) : Fin (m + m) → Fin n → ℤ :=
  Fin.append g (fun i => if g i ∈ F then -g i else 0)

lemma dotProductHom_sum_nsmul {n m : ℕ} (g : Fin m → Fin n → ℤ) (y : Fin n → ℤ) (a : Fin m → ℕ) :
    dotProductHom y (∑ i, a i • g i) = ∑ i, (a i : ℤ) * dotProductHom y (g i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, nsmul_eq_mul]

section
variable {n m : ℕ} (g : Fin m → Fin n → ℤ) (F : Set (Fin n → ℤ))
  (hFQ : F ⊆ AddSubmonoid.closure (Set.range g)) (h0 : (0 : Fin n → ℤ) ∈ F)
  (hface : ∀ a ∈ AddSubmonoid.closure (Set.range g), ∀ b ∈ AddSubmonoid.closure (Set.range g),
    a + b ∈ F ↔ a ∈ F ∧ b ∈ F)
include hFQ hface

lemma nonneg_of_nonneg_faceConstraints (y : Fin n → ℤ) (hy : ∀ i, 0 ≤ dotProductHom y (faceConstraints g F i)) :
    (∀ i, 0 ≤ dotProductHom y (g i)) ∧ (∀ q ∈ AddSubmonoid.closure (Set.range g), 0 ≤ dotProductHom y q) ∧ (∀ q ∈ F, dotProductHom y q = 0) := by
  have hg : ∀ i, 0 ≤ dotProductHom y (g i) := fun i => by simpa [faceConstraints] using hy (Fin.castAdd m i)
  have hgF : ∀ i, g i ∈ F → dotProductHom y (g i) = 0 := fun i hi => by
    have := hy (Fin.natAdd m i)
    rw [faceConstraints, Fin.append_right, if_pos hi, map_neg] at this
    linarith [hg i]
  refine ⟨hg, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨a, rfl⟩ := (mem_closure_range_iff g).1 hq
    rw [dotProductHom_sum_nsmul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hg i)
  · obtain ⟨a, rfl⟩ := (mem_closure_range_iff g).1 (hFQ hq)
    rw [dotProductHom_sum_nsmul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    · rw [hgF i (mem_of_sum_nsmul_mem_of_ne_zero g F hFQ hface a hq i hi), mul_zero]

include h0 in
lemma exists_add_mem_closure_of_nsmul_eq_sum (hsat : ∀ a, ∀ N : ℕ, 0 < N → N • a ∈ AddSubmonoid.closure (Set.range g) →
      a ∈ AddSubmonoid.closure (Set.range g))
    (v : Fin n → ℤ) (D : ℕ) (hD : 0 < D) (z : Fin (m + m) → ℕ) (hz : D • v = ∑ i, z i • faceConstraints g F i) :
    ∃ f ∈ F, v + f ∈ AddSubmonoid.closure (Set.range g) := by
  rw [Fin.sum_univ_add] at hz
  simp only [faceConstraints, Fin.append_left, Fin.append_right] at hz
  set f := ∑ i, z (Fin.natAdd m i) • (if g i ∈ F then g i else 0) with hfdef
  have hf : f ∈ F := sum_mem_face g F hFQ h0 hface _ _ fun i _ => nsmul_mem_face g F hFQ h0 hface (by
    split_ifs with h
    · exact h
    · exact h0) _
  have h0s : (∑ i, z (Fin.natAdd m i) • (if g i ∈ F then -g i else 0)) + f = 0 := by
    rw [hfdef, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
  have hQ : D • v + f ∈ AddSubmonoid.closure (Set.range g) := by
    rw [hz, add_assoc, h0s, add_zero]
    exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (mem_closure_range g _) _
  refine ⟨f, hf, hsat _ D hD ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  have e : (k + 1) • (v + f) = ((k + 1) • v + f) + k • f := by rw [smul_add, succ_nsmul f]; abel
  rw [e]
  exact AddSubmonoid.add_mem _ hQ (AddSubmonoid.nsmul_mem _ (hFQ hf) k)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality
