import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedPoints

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes
namespace FiniteConeCoordinates

variable {n : ℕ} {r : Fin n → ℕ}

theorem markedCoeffOn_congr {D : SubdivisionStepData n r} {i : Fin n} {ω ρ : Finset (RatVec (r i))} (h : D.markedPoint i ω = D.markedPoint i ρ)
    (p : RatVec (r i)) : D.markedCoeffOn i ω p = D.markedCoeffOn i ρ p := by
  unfold SubdivisionStepData.markedCoeffOn; rw [h]

theorem markedCoeffOn_eq_zero_of_markedPoint_eq_zero (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n} {ρ : Finset (RatVec (r i))}
    (h : D.markedPoint i ρ = 0) (p : RatVec (r i)) : D.markedCoeffOn i ρ p = 0 := by
  unfold SubdivisionStepData.markedCoeffOn
  rw [dif_neg]
  rw [h]
  simp [SubdivisionStepData.support, coords_zero hExistsUniqueCoordinates hD i]

theorem markedCoeffOn_nonneg (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) (p : RatVec (r i)) :
    0 ≤ D.markedCoeffOn i ρ p := by
  unfold SubdivisionStepData.markedCoeffOn
  split_ifs with h
  · exact Finset.le_inf' _ _ (fun b _ => div_nonneg (coords_nonneg D i p b) (coords_nonneg D i _ b))
  · exact le_rfl

end FiniteConeCoordinates

theorem markedPointDecompositionOnSimplex (hExistsUniqueCoordinates : ExistsUniqueCoordinates) (hMemConeIffSupportSubset : MemConeIffSupportSubset) : MarkedPointDecompositionOnSimplex := by
  intro n r D hD i ρ hρ p hp
  set μ := D.markedPoint i ρ with hμ
  have hpA := FiniteConeCoordinates.coords_of_mem_finiteCone_simplex hExistsUniqueCoordinates hMemConeIffSupportSubset hD hρ hp
  have hμc : μ ∈ finiteCone ρ := FiniteConeCoordinates.markedPoint_mem_finiteCone D i ρ
  have hμA := FiniteConeCoordinates.coords_of_mem_finiteCone_simplex hExistsUniqueCoordinates hMemConeIffSupportSubset hD hρ hμc
  have hcp := simplexCoordsAreCoords_of_existsUniqueCoordinates hExistsUniqueCoordinates n r D hD i p (FiniteConeCoordinates.mem_cellCone_of_mem_finiteCone_simplex hD hρ hp)
  have hcμ := simplexCoordsAreCoords_of_existsUniqueCoordinates hExistsUniqueCoordinates n r D hD i μ (FiniteConeCoordinates.mem_cellCone_of_mem_finiteCone_simplex hD hρ hμc)
  have hωt : D.s.IsSimplex i (D.support i p) := hcp.2.2.1
  have hωρ : D.support i p ⊆ ρ := fun v hv => by
    by_contra h
    have h0 := hpA.1 v h
    have := (Finset.mem_filter.mp hv).2
    rw [h0] at this
    exact lt_irrefl _ this
  have h41 := markedPointOfSubset n r D.X D.s D.M hD.good hD.st hD.simp hD.mark i (D.support i p) ρ hρ hωρ
  have hx : D.markedCoeff i p = D.markedCoeffOn i ρ p ∧ (D.markedPoint i (D.support i p) = μ ∨ D.markedCoeff i p = 0) := by
    by_cases hc : μ ∈ finiteCone (D.support i p)
    · have he : D.markedPoint i (D.support i p) = μ := h41.1 hc
      exact ⟨FiniteConeCoordinates.markedCoeffOn_congr he p, Or.inl he⟩
    · have he : D.markedPoint i (D.support i p) = 0 := h41.2 hc
      have hx0 : D.markedCoeff i p = 0 := FiniteConeCoordinates.markedCoeffOn_eq_zero_of_markedPoint_eq_zero hExistsUniqueCoordinates hD he p
      have hn : ¬ ∀ v, 0 < D.coords i μ v → v ∈ D.support i p := fun h =>
        hc ((hMemConeIffSupportSubset _ _ _ _ _ _ (hD.simp i) hcμ hωt).mpr h)
      push Not at hn
      obtain ⟨v, hv1, hv2⟩ := hn
      have hvA : v ∈ D.s.A i := by
        by_contra h; rw [hcμ.2.1 v h] at hv1; exact lt_irrefl _ hv1
      have hpv : D.coords i p v = 0 :=
        le_antisymm (not_lt.mp fun h => hv2 (Finset.mem_filter.mpr ⟨hvA, h⟩)) (FiniteConeCoordinates.coords_nonneg D i p v)
      have hvs : v ∈ D.support i μ := Finset.mem_filter.mpr ⟨hvA, hv1⟩
      have hxr : D.markedCoeffOn i ρ p = 0 := by
        unfold SubdivisionStepData.markedCoeffOn
        rw [dif_pos ⟨v, hvs⟩]
        apply le_antisymm
        · exact (Finset.inf'_le _ hvs).trans (by simp [hpv])
        · exact Finset.le_inf' _ _ (fun b _ =>
            div_nonneg (FiniteConeCoordinates.coords_nonneg D i p b) (FiniteConeCoordinates.coords_nonneg D i _ b))
      exact ⟨hx0.trans hxr.symm, Or.inr hx0⟩
  have hy : ∀ a, D.residualCoeff i p a = D.coords i p a - D.markedCoeff i p * D.coords i μ a := by
    intro a
    show D.coords i p a - D.markedCoeff i p * D.coords i (D.markedPoint i (D.support i p)) a = _
    rcases hx.2 with h | h
    · rw [h]
    · rw [h, zero_mul, zero_mul]
  have hy0 : ∀ a, 0 ≤ D.residualCoeff i p a := by
    intro a; rw [hy a]
    rcases (FiniteConeCoordinates.coords_nonneg D i μ a).lt_or_eq with h | h
    · have haA : a ∈ D.s.A i := hρ.1 (by
        by_contra hh; rw [hμA.1 a hh] at h; exact lt_irrefl _ h)
      have has : a ∈ D.support i μ := Finset.mem_filter.mpr ⟨haA, h⟩
      have hle : D.markedCoeff i p ≤ D.coords i p a / D.coords i μ a := by
        rw [hx.1]; unfold SubdivisionStepData.markedCoeffOn; rw [dif_pos ⟨a, has⟩]; exact Finset.inf'_le _ has
      rw [le_div_iff₀ h] at hle; linarith
    · rw [← h, mul_zero, sub_zero]; exact FiniteConeCoordinates.coords_nonneg D i p a
  refine ⟨hx.1, hx.1 ▸ FiniteConeCoordinates.markedCoeffOn_nonneg D i ρ p, fun hm => ?_, hy, hy0, fun a ha => ?_, ?_⟩
  · rw [hx.1]
    refine FiniteConeCoordinates.markedCoeffOn_eq_zero_of_markedPoint_eq_zero hExistsUniqueCoordinates hD ?_ p
    show markedPointOf D.M i ρ = 0
    unfold markedPointOf; exact dif_neg hm
  · rw [hy a, hpA.1 a ha, hμA.1 a ha]; ring
  · simp_rw [hy, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [← hpA.2, ← hμA.2]; abel

end Desingularization.SemistableReduction.RationalConeComplexes
