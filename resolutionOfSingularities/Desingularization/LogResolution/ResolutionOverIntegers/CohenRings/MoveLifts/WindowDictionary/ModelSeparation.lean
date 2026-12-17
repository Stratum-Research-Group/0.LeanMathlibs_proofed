import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormalizationDomination
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace MoveInvariantSeminorm

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_dominates_of_mem_spec_chart {O R0 R1 R2 : Subalgebra k K} {JR : Set K} {j1 j2 : K} (hj1 : j1 ∈ JR) (hj2 : j2 ∈ JR)
    (h10 : j1 ≠ 0) (h20 : j2 ≠ 0)
    (hR1 : R1 ∈ spec (normalization (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j1) '' JR))))
    (hR2 : R2 ∈ spec (normalization (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j2) '' JR))))
    (d1 : Dominates O R1) (d2 : Dominates O R2) : R2 ≤ R1 := by
  set B1 := Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j1) '' JR) with hB1
  set B2 := Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j2) '' JR) with hB2
  have hB1R1 : ∀ y ∈ B1, y ∈ R1 := fun y hy => le_of_mem_spec hR1 (le_normalize B1 hy)
  have hB2R2 : ∀ y ∈ B2, y ∈ R2 := fun y hy => le_of_mem_spec hR2 (le_normalize B2 hy)
  set u := j2 / j1 with hu_def
  have hu : u ∈ B1 := Algebra.subset_adjoin (Or.inr ⟨j2, hj2, rfl⟩)
  have hu0 : u ≠ 0 := div_ne_zero h20 h10
  have hui : u⁻¹ ∈ O := by
    rw [hu_def, inv_div]
    exact d2.1 (hB2R2 _ (Algebra.subset_adjoin (Or.inr ⟨j1, hj1, rfl⟩)))
  have huR : u⁻¹ ∈ R1 := inv_mem_of_dominates d1 (hB1R1 _ hu) hu0 hui
  have hD : ∀ c ∈ B2, ∃ n : ℕ, u ^ n * c ∈ B1 := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨f, hf, rfl⟩
      · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl hx)⟩
      · refine ⟨1, ?_⟩
        have e : u ^ 1 * (f / j2) = f / j1 := by rw [hu_def]; field_simp
        rw [e]; exact Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact B1.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨n + m, ?_⟩
      have e : u ^ (n + m) * (x + y) = u ^ m * (u ^ n * x) + u ^ n * (u ^ m * y) := by ring
      rw [e]
      exact B1.add_mem (B1.mul_mem (pow_mem hu _) hn) (B1.mul_mem (pow_mem hu _) hm)
    | mul x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨n + m, ?_⟩
      have e : u ^ (n + m) * (x * y) = (u ^ n * x) * (u ^ m * y) := by ring
      rw [e]
      exact B1.mul_mem hn hm
  have hA2 : normalization B2 ≤ R1 := by
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨N, hN⟩ := exists_isIntegral_pow_mul hu hD hx
    have hy : u ^ N * x ∈ R1 := le_of_mem_spec hR1 (Algebra.subset_adjoin hN)
    have e : x = u⁻¹ ^ N * (u ^ N * x) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
    rw [e]
    exact R1.mul_mem (pow_mem huR _) hy
  obtain ⟨q2, -, rfl⟩ := hR2
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA2 hx
  · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact q2.zero_mem)
    have hbO : (b : K)⁻¹ ∈ O := d2.1 (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))
    exact inv_mem_of_dominates d1 (hA2 b.2) hb0 hbO

end MoveInvariantSeminorm

theorem modelsSeparated (k : Type u) [CommRing k] : ModelIsSeparated k := by
  intro K' _ _ j F W hW R1 h1 R2 h2 O hO d1 d2
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R01, hR01, j1, hj1, h10, A1, rfl, hs1, e1⟩ := h1
  obtain ⟨R02, hR02, j2, hj2, h20, A2, rfl, hs2, e2⟩ := h2
  have h : R01 = R02 := F.var.2 R01 hR01 R02 hR02 O hO ⟨e1.1.trans d1.1, e1.2.trans d1.2⟩
    ⟨e2.1.trans d2.1, e2.2.trans d2.2⟩
  subst h
  exact le_antisymm (MoveInvariantSeminorm.le_of_dominates_of_mem_spec_chart hj2 hj1 h20 h10 hs2 hs1 d2 d1)
    (MoveInvariantSeminorm.le_of_dominates_of_mem_spec_chart hj1 hj2 h10 h20 hs1 hs2 d1 d2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
