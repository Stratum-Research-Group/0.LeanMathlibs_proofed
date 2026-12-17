import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceConstraints
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ConeDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality
open Classical

def linealitySet {k m : ℕ} (g : Fin m → Fin k → ℤ) : Set (Fin k → ℤ) :=
  {q | q ∈ AddSubmonoid.closure (Set.range g) ∧ -q ∈ AddSubmonoid.closure (Set.range g)}

lemma linealitySet_subset_closure {k m : ℕ} (g : Fin m → Fin k → ℤ) : linealitySet g ⊆ AddSubmonoid.closure (Set.range g) :=
  fun _ h => h.1

lemma zero_mem_linealitySet {k m : ℕ} (g : Fin m → Fin k → ℤ) : (0 : Fin k → ℤ) ∈ linealitySet g :=
  ⟨AddSubmonoid.zero_mem _, by rw [neg_zero]; exact AddSubmonoid.zero_mem _⟩

lemma add_mem_linealitySet_iff {k m : ℕ} (g : Fin m → Fin k → ℤ) : ∀ a ∈ AddSubmonoid.closure (Set.range g),
    ∀ b ∈ AddSubmonoid.closure (Set.range g), a + b ∈ linealitySet g ↔ a ∈ linealitySet g ∧ b ∈ linealitySet g := by
  intro a ha b hb
  constructor
  · rintro ⟨-, hn⟩
    refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
    · have e : -a = -(a + b) + b := by abel
      rw [e]; exact AddSubmonoid.add_mem _ hn hb
    · have e : -b = -(a + b) + a := by abel
      rw [e]; exact AddSubmonoid.add_mem _ hn ha
  · rintro ⟨⟨-, hna⟩, ⟨-, hnb⟩⟩
    refine ⟨AddSubmonoid.add_mem _ ha hb, ?_⟩
    rw [neg_add]; exact AddSubmonoid.add_mem _ hna hnb

lemma nsmul_mem_closure_of_eq_sum_faceConstraints {k m : ℕ} (g : Fin m → Fin k → ℤ) (v : Fin k → ℤ) (D : ℕ) (z : Fin (m + m) → ℕ)
    (hz : D • v = ∑ i, z i • faceConstraints g (linealitySet g) i) : D • v ∈ AddSubmonoid.closure (Set.range g) := by
  have hFQ := linealitySet_subset_closure g
  have h0 := zero_mem_linealitySet g
  have hface := add_mem_linealitySet_iff g
  rw [Fin.sum_univ_add] at hz
  simp only [faceConstraints, Fin.append_left, Fin.append_right] at hz
  set f := ∑ i, z (Fin.natAdd m i) • (if g i ∈ linealitySet g then g i else 0) with hfdef
  have hf : f ∈ linealitySet g := sum_mem_face g (linealitySet g) hFQ h0 hface _ _ fun i _ => nsmul_mem_face g (linealitySet g) hFQ h0 hface (by
    split_ifs with h
    · exact h
    · exact h0) _
  have h0s : (∑ i, z (Fin.natAdd m i) • (if g i ∈ linealitySet g then -g i else 0)) + f = 0 := by
    rw [hfdef, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
  have hQ : D • v + f ∈ AddSubmonoid.closure (Set.range g) := by
    rw [hz, add_assoc, h0s, add_zero]
    exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (mem_closure_range g _) _
  have e : D • v = (D • v + f) + -f := by abel
  rw [e]; exact AddSubmonoid.add_mem _ hQ hf.2

theorem exists_nsmul_mem_closure_of_dual_nonneg {k m : ℕ} (g : Fin m → Fin k → ℤ) (w : Fin k → ℤ)
    (hw : ∀ lam : (Fin k → ℤ) →+ ℤ, (∀ q ∈ AddSubmonoid.closure (Set.range g), 0 ≤ lam q) →
      (∀ q ∈ AddSubmonoid.closure (Set.range g), -q ∈ AddSubmonoid.closure (Set.range g) → lam q = 0) →
      (∀ q ∈ AddSubmonoid.closure (Set.range g), -q ∉ AddSubmonoid.closure (Set.range g) → 0 < lam q) →
      0 ≤ lam w) :
    ∃ N : ℕ, 0 < N ∧ N • w ∈ AddSubmonoid.closure (Set.range g) := by
  have hFQ := linealitySet_subset_closure g
  have h0 := zero_mem_linealitySet g
  have hface := add_mem_linealitySet_iff g
  have hpos : ∀ i, ∃ y : Fin k → ℤ, (∀ j, 0 ≤ dotProductHom y (faceConstraints g (linealitySet g) j)) ∧ (g i ∉ linealitySet g → 0 < dotProductHom y (g i)) := by
    intro i
    by_cases hi : g i ∈ linealitySet g
    · exact ⟨0, fun j => by simp [dotProductHom_apply], fun h => absurd hi h⟩
    rcases farkas_alternative (faceConstraints g (linealitySet g)) (-g i) with ⟨y, hy, hyv⟩ | ⟨D, hD, z, hz⟩
    · exact ⟨y, hy, fun _ => by rw [map_neg] at hyv; linarith⟩
    · have hQ := nsmul_mem_closure_of_eq_sum_faceConstraints g _ D z hz
      exfalso; apply hi
      refine ⟨mem_closure_range g i, ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, D = j + 1 := ⟨D - 1, by omega⟩
      have e : -g i = j • g i + (j + 1) • (-g i) := by rw [succ_nsmul, smul_neg]; abel
      rw [e]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ (mem_closure_range g i) _) hQ
  choose Y hY0 hY using hpos
  have hy0c : ∀ j, 0 ≤ dotProductHom (∑ i, Y i) (faceConstraints g (linealitySet g) j) := fun j => by
    rw [dotProductHom_sum_left]; exact Finset.sum_nonneg fun i _ => hY0 i j
  obtain ⟨hy0g, hy0Q, hy0F⟩ := nonneg_of_nonneg_faceConstraints g (linealitySet g) hFQ hface _ hy0c
  have hy0pos : ∀ q ∈ AddSubmonoid.closure (Set.range g), q ∉ linealitySet g → 0 < dotProductHom (∑ i, Y i) q := by
    intro q hq hqF
    obtain ⟨a, rfl⟩ := (mem_closure_range_iff g).1 hq
    obtain ⟨i, hai, hgi⟩ := exists_ne_zero_not_mem_of_sum_nsmul_not_mem g (linealitySet g) hFQ h0 hface a hqF
    rw [dotProductHom_sum_nsmul]
    have h1 : 0 < dotProductHom (∑ i, Y i) (g i) := by
      rw [dotProductHom_sum_left]
      exact lt_of_lt_of_le (hY i hgi) (Finset.single_le_sum (f := fun j => dotProductHom (Y j) (g i))
        (fun j _ => (nonneg_of_nonneg_faceConstraints g (linealitySet g) hFQ hface (Y j) (hY0 j)).1 i) (Finset.mem_univ i))
    have h2 : (0:ℤ) < (a i : ℤ) * dotProductHom (∑ i, Y i) (g i) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hai) h1
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun j => (a j : ℤ) * dotProductHom (∑ i, Y i) (g j))
      (fun j _ => mul_nonneg (by positivity) (hy0g j)) (Finset.mem_univ i))
  rcases farkas_alternative (faceConstraints g (linealitySet g)) w with ⟨y, hy, hyw⟩ | ⟨D, hD, z, hz⟩
  · exfalso
    obtain ⟨-, hyQ, hyF⟩ := nonneg_of_nonneg_faceConstraints g (linealitySet g) hFQ hface y hy
    obtain ⟨N, hN⟩ := exists_nat_gt (dotProductHom (∑ i, Y i) w)
    have h := hw (dotProductHom (N • y + ∑ i, Y i))
      (fun q hq => by
        rw [dotProductHom_add_left, dotProductHom_nsmul_left]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hyQ q hq)) (hy0Q q hq))
      (fun q hq hnq => by rw [dotProductHom_add_left, dotProductHom_nsmul_left, hyF q ⟨hq, hnq⟩, hy0F q ⟨hq, hnq⟩]; ring)
      (fun q hq hnq => by
        rw [dotProductHom_add_left, dotProductHom_nsmul_left]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (hyQ q hq))
          (hy0pos q hq fun h => hnq h.2))
    rw [dotProductHom_add_left, dotProductHom_nsmul_left] at h
    have h3 : (N : ℤ) * dotProductHom y w ≤ (N : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg N)
    linarith
  · exact ⟨D, hD, nsmul_mem_closure_of_eq_sum_faceConstraints g w D z hz⟩

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ConeDuality
