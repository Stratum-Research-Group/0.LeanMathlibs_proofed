import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TruncationVertices
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ} {ι : Type} [Fintype ι]
variable {Q : AddSubmonoid (Fin r → ℤ)} {G : Finset (Fin r → ℤ)} {φ : ι → ((Fin r → ℤ) →+ ℤ)}
  {W : (Fin r → ℤ) →+ ℤ} {N : ℕ}

lemma mem_of_mem_generators (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q) {l : Fin r → ℤ} (hl : l ∈ G) : l ∈ Q :=
  hG ▸ AddSubmonoid.subset_closure (Finset.mem_coe.mpr hl)

lemma coneTruncationData_truncationVertices (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a)
    (hW : ∀ a ∈ Q, 0 ≤ W a) (hN : 0 < N) (hdiv : ∀ l ∈ G, 0 < W l → W l ∣ (N : ℤ)) {j : Fin r → ℤ}
    (hj : j ∈ truncationVertices Q G W N) : ConeTruncationData Q G φ W N (truncationVertices Q G W N) j := by
  refine ⟨hG, hQ, hW, hN, ?_, ?_, ?_, hj⟩
  · rintro g (⟨l, ⟨hlG, hlpos⟩, rfl⟩ | hg)
    · exact zsmul_mem_of_nonneg (Int.ediv_nonneg (Nat.cast_nonneg _) hlpos.le) (mem_of_mem_generators hG hlG)
    · exact hg.1
  · rintro g (⟨l, ⟨hlG, hlpos⟩, rfl⟩ | hg)
    · rw [map_zsmul, smul_eq_mul, Int.ediv_mul_cancel (hdiv l hlG hlpos)]
    · exact hg.2.1
  · intro l hl hpos
    exact ⟨_, Or.inl ⟨l, ⟨hl, hpos⟩, rfl⟩, by rw [smul_smul, Int.mul_ediv_cancel' (hdiv l hl hpos)]⟩

lemma exists_mem_truncationVertices_sub_mem (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q) (hW : ∀ a ∈ Q, 0 ≤ W a)
    {a : Fin r → ℤ} (ha : a ∈ Q) (haN : (N : ℤ) ≤ W a) : ∃ g ∈ truncationVertices Q G W N, a - g ∈ Q := by
  classical
  rw [← hG] at ha
  obtain ⟨f, -, hf⟩ := AddSubmonoid.mem_closure_finset.mp ha
  obtain ⟨g, hgdef⟩ : ∃ g, g = ∑ x ∈ G, min (f x) N • x := ⟨_, rfl⟩
  have hsplit : a = g + ∑ x ∈ G, (f x - min (f x) N) • x := by
    rw [← hf, hgdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, Nat.add_sub_cancel' (min_le_left _ _)]
  have hgQ : g ∈ Q := by
    rw [hgdef]; exact sum_mem fun x hx => AddSubmonoid.nsmul_mem _ (mem_of_mem_generators hG hx) _
  have hWg : (N : ℤ) ≤ W g := by
    have hWgs : W g = ∑ x ∈ G, ((min (f x) N : ℕ) : ℤ) * W x := by
      rw [hgdef, map_sum]; exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
    have hWa : W a = ∑ x ∈ G, ((f x : ℕ) : ℤ) * W x := by
      rw [← hf, map_sum]; exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
    by_cases hbig : ∃ l ∈ G, 0 < W l ∧ N < f l
    · obtain ⟨l, hl, hWl, hfl⟩ := hbig
      have := Finset.single_le_sum (f := fun x => ((min (f x) N : ℕ) : ℤ) * W x)
        (fun x hx => mul_nonneg (by positivity) (hW x (mem_of_mem_generators hG hx))) hl
      rw [hWgs]; rw [min_eq_right hfl.le] at this; nlinarith
    · push Not at hbig
      rw [hWgs]; rw [hWa] at haN
      have : ∑ x ∈ G, ((min (f x) N : ℕ) : ℤ) * W x = ∑ x ∈ G, ((f x : ℕ) : ℤ) * W x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases (hW x (mem_of_mem_generators hG hx)).lt_or_eq with hpos | h0
        · rw [min_eq_left (hbig x hx hpos)]
        · rw [← h0, mul_zero, mul_zero]
      rw [this]; exact haN
  refine ⟨g, Or.inr ⟨hgQ, hWg, fun x => min (f x) N, fun x => min_le_right _ _, hgdef⟩, ?_⟩
  rw [hsplit, add_sub_cancel_left]
  exact sum_mem fun x hx => AddSubmonoid.nsmul_mem _ (mem_of_mem_generators hG hx) _

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation
