import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedPointCoordinates
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ChartCoefficients
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RefinedPointLevels

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

variable {n : ℕ} {r : Fin n → ℕ}

theorem markedPoint_mem_finiteCone (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) : D.markedPoint i ρ ∈ finiteCone ρ :=
  markedPointOf_mem_finiteCone D.M i ρ

theorem exists_nsmul_markedPoint_mem_refinedPoints (hCo : SimplexCoordsAreCoords) (hMemConeIffSupportSubset : MemConeIffSupportSubset) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ R : Finset (RatVec (r i))} (hch : D.IsChart i ρ R) (hm : Marks D.M i ρ) :
    ∃ t : ℕ, 0 < t ∧ (t : ℚ) • D.markedPoint i ρ ∈ D.A' i := by
  obtain ⟨t, ht⟩ := hD.ediv i ρ hch.1.isTight hm
  have h := chartCoeffsOfCombination hCo hMemConeIffSupportSubset hMarkedPointDecompOnSimplex n r D hD i ρ R hch t (fun _ => 0) (by positivity)
    (fun _ => le_refl _) (fun h => absurd hm h)
  simp only [zero_smul, sum_const_zero, add_zero] at h
  obtain ⟨hx, hyR, hyoff⟩ := h
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · exfalso
      rw [h0] at ht
      have h1 : (1 : ℚ) ≤ D.e := by exact_mod_cast hD.epos
      have h2 := level_pos hD
      simp at ht
      rcases ht with h | h
      · have := hD.epos; omega
      · have := hD.st.cpos; omega
    · exact h0
  refine ⟨t, ht0, (hD.pts i _).2 ⟨?_, ?_, ⟨t, by rw [hx]; simp⟩, fun a => ?_⟩⟩
  · exact mem_cellCone_of_mem_finiteCone_simplex hD hch.1.isTight (smul_mem_finiteCone_of_nonneg (by positivity) (markedPoint_mem_finiteCone D i ρ))
  · rw [map_smul, smul_eq_mul, ← ht]
  · by_cases ha : a ∈ R
    · exact ⟨0, by rw [hyR a ha]; simp⟩
    · exact ⟨0, by rw [hyoff a ha]; simp⟩

theorem support_markedPoint_nonempty (hCo : SimplexCoordsAreCoords) (hMemConeIffSupportSubset : MemConeIffSupportSubset) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ : Finset (RatVec (r i))} (hρ : D.s.IsSimplex i ρ) (hm : Marks D.M i ρ) :
    (D.support i (D.markedPoint i ρ)).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hμM : D.markedPoint i ρ ∈ D.M i ∩ halfOpenBox ρ := markedPointOf_mem_inter_halfOpenBox_of_marks D.M i ρ hm
  have hμ0 := (hD.mark.mem i _ hμM.1).2.2
  obtain ⟨-, hsum, hnn⟩ := coords_support_and_repr_of_mem_finiteCone hCo hMemConeIffSupportSubset hD hρ (markedPoint_mem_finiteCone D i ρ)
  apply hμ0
  rw [hsum]
  apply sum_eq_zero
  intro a ha
  have : D.coords i (D.markedPoint i ρ) a = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hnn a)
    have : a ∈ D.support i (D.markedPoint i ρ) := mem_filter.2 ⟨hρ.1 ha, hlt⟩
    rw [h] at this
    exact absurd this (notMem_empty a)
  rw [this, zero_smul]

theorem exists_linearForm_eq_coords_div_coords_markedPoint (hCo : SimplexCoordsAreCoords) (hMemConeIffSupportSubset : MemConeIffSupportSubset) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ : Finset (RatVec (r i))} (hfull : IsFullContactSet (D.s.A i) (D.s.w i) ρ) (hm : Marks D.M i ρ)
    {b : RatVec (r i)} (hbρ : b ∈ ρ) (hb : 0 < D.coords i (D.markedPoint i ρ) b) :
    ∃ m : LinearForm (r i), (∀ p ∈ finiteCone ρ, D.markedCoeff i p ≤ m p) ∧
      (∀ p ∈ finiteCone ρ, m p = D.markedCoeff i p → p ∈ finiteCone (D.chartGenerators i ρ (ρ.erase b))) ∧
      (∀ p ∈ finiteCone (D.chartGenerators i ρ (ρ.erase b)), p ∈ finiteCone ρ ∧ m p = D.markedCoeff i p) ∧
      (∀ p ∈ finiteCone ρ, m p = D.coords i p b / D.coords i (D.markedPoint i ρ) b) := by
  classical
  have hρT : D.s.IsSimplex i ρ := hfull.isTight
  have hρI : IsLinearIndep ρ := hD.simp i ρ hρT
  have hch : D.IsChart i ρ (ρ.erase b) := ⟨hfull, Or.inr ⟨hm, b, hbρ, hb, rfl⟩⟩
  obtain ⟨m, hmv⟩ := exists_linearForm_eq_on_of_isLinearIndep hρI (fun a => if a = b then 1 / D.coords i (D.markedPoint i ρ) b else 0)
  have hbs : b ∈ D.support i (D.markedPoint i ρ) := mem_filter.2 ⟨hρT.1 hbρ, hb⟩
  have hm1 : ∀ p ∈ finiteCone ρ, m p = D.coords i p b / D.coords i (D.markedPoint i ρ) b := by
    intro p hp
    obtain ⟨-, hpsum, -⟩ := coords_support_and_repr_of_mem_finiteCone hCo hMemConeIffSupportSubset hD hρT hp
    calc m p = m (∑ a ∈ ρ, D.coords i p a • a) := by rw [← hpsum]
      _ = ∑ a ∈ ρ, D.coords i p a * m a := by rw [map_sum]; simp only [map_smul, smul_eq_mul]
      _ = D.coords i p b / D.coords i (D.markedPoint i ρ) b := by
        rw [sum_eq_single b]
        · rw [hmv b hbρ, if_pos rfl, mul_one_div]
        · intro a ha hab
          rw [hmv a ha, if_neg hab, mul_zero]
        · intro h; exact absurd hbρ h
  have hxle : ∀ p ∈ finiteCone ρ, D.markedCoeff i p ≤ D.coords i p b / D.coords i (D.markedPoint i ρ) b := by
    intro p hp
    obtain ⟨hx1, -⟩ := hMarkedPointDecompOnSimplex n r D hD i ρ hρT p hp
    rw [hx1]
    unfold SubdivisionStepData.markedCoeffOn
    rw [dif_pos ⟨b, hbs⟩]
    exact inf'_le _ hbs
  refine ⟨m, fun p hp => (hm1 p hp).symm ▸ hxle p hp, ?_, ?_, hm1⟩
  · intro p hp heq
    obtain ⟨-, hx0, -, hy, hy0, -, hrep⟩ := hMarkedPointDecompOnSimplex n r D hD i ρ hρT p hp
    have hyb : D.residualCoeff i p b = 0 := by
      rw [hy b, ← heq, hm1 p hp, div_mul_cancel₀ _ (ne_of_gt hb), sub_self]
    rw [← add_sum_erase ρ _ hbρ, hyb, zero_smul, zero_add] at hrep
    rw [hrep]
    exact add_mem_finiteCone_of_mem_of_mem (smul_mem_finiteCone_of_nonneg hx0 (mem_finiteCone_of_mem_finset (mem_insert_self _ _)))
      (sum_mem_finiteCone _ _ fun a ha => smul_mem_finiteCone_of_nonneg (hy0 a) (mem_finiteCone_of_mem_finset (mem_insert_of_mem ha)))
  · intro p hp
    obtain ⟨ξ, η, hξ, hη, hpe⟩ := exists_coeffs_of_mem_finiteCone_insert hp
    subst hpe
    have hpc : ξ • D.markedPoint i ρ + ∑ a ∈ ρ.erase b, η a • a ∈ finiteCone ρ :=
      add_mem_finiteCone_of_mem_of_mem (smul_mem_finiteCone_of_nonneg hξ (markedPoint_mem_finiteCone D i ρ))
        (sum_mem_finiteCone _ _ fun a ha => smul_mem_finiteCone_of_nonneg (hη a) (mem_finiteCone_of_mem_finset (mem_of_mem_erase ha)))
    obtain ⟨hx, -, hyoff⟩ := chartCoeffsOfCombination hCo hMemConeIffSupportSubset hMarkedPointDecompOnSimplex n r D hD i ρ _ hch ξ η hξ hη (fun h => absurd hm h)
    obtain ⟨-, -, -, hy, -⟩ := hMarkedPointDecompOnSimplex n r D hD i ρ hρT _ hpc
    refine ⟨hpc, ?_⟩
    have hyb := hyoff b (by simp)
    rw [hy b, hx] at hyb
    rw [hm1 _ hpc, hx]
    have : D.coords i (ξ • D.markedPoint i ρ + ∑ a ∈ ρ.erase b, η a • a) b = ξ * D.coords i (D.markedPoint i ρ) b := by
      linarith
    rw [this, mul_div_cancel_right₀ ξ (ne_of_gt hb)]

theorem finiteCone_refinedPoints_subset_of_marks (hCo : SimplexCoordsAreCoords) (hMemConeIffSupportSubset : MemConeIffSupportSubset) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ R : Finset (RatVec (r i))} (hch : D.IsChart i ρ R) (hm : Marks D.M i ρ) :
    finiteCone (D.chartGenerators i ρ R) ⊆ finiteCone (D.chartRefinedPoints i ρ R) := by
  classical
  have hRρ : R ⊆ ρ := by
    rcases hch.2 with ⟨_, hR⟩ | ⟨_, b, _, _, hR⟩
    · rw [hR]
    · rw [hR]; exact erase_subset b ρ
  apply finiteCone_subset_of_forall_mem
  intro v hv
  rw [SubdivisionStepData.chartGenerators, mem_insert] at hv
  rcases hv with rfl | hvR
  · obtain ⟨t, ht0, htA⟩ := exists_nsmul_markedPoint_mem_refinedPoints hCo hMemConeIffSupportSubset hMarkedPointDecompOnSimplex hD hch hm
    have htB : (t : ℚ) • D.markedPoint i ρ ∈ D.chartRefinedPoints i ρ R :=
      mem_filter.2 ⟨htA, smul_mem_finiteCone_of_nonneg (by positivity) (mem_finiteCone_of_mem_finset (mem_insert_self _ _))⟩
    have ht' : (t : ℚ) ≠ 0 := by positivity
    have : D.markedPoint i ρ = (1 / (t : ℚ)) • ((t : ℚ) • D.markedPoint i ρ) := by
      rw [smul_smul, one_div, inv_mul_cancel₀ ht', one_smul]
    rw [this]
    exact smul_mem_finiteCone_of_nonneg (by positivity) (mem_finiteCone_of_mem_finset htB)
  · have heA := smul_vertex_mem_refinedPoints hMarkedPointDecompOnSimplex hD hch.1.isTight (hRρ hvR)
    have heB : (D.e : ℚ) • v ∈ D.chartRefinedPoints i ρ R :=
      mem_filter.2 ⟨heA, smul_mem_finiteCone_of_nonneg (by positivity) (mem_finiteCone_of_mem_finset (mem_insert_of_mem hvR))⟩
    have he' : (D.e : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ D.e := by exact_mod_cast hD.epos
      positivity
    have : v = (1 / (D.e : ℚ)) • ((D.e : ℚ) • v) := by
      rw [smul_smul, one_div, inv_mul_cancel₀ he', one_smul]
    rw [this]
    exact smul_mem_finiteCone_of_nonneg (by positivity) (mem_finiteCone_of_mem_finset heB)

theorem chartContactAndCover (hCo : SimplexCoordsAreCoords) (hMemConeIffSupportSubset : MemConeIffSupportSubset) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) : ChartContactAndCover := by
  intro n r D hD i ρ hfull hm
  classical
  have hρT : D.s.IsSimplex i ρ := hfull.isTight
  refine ⟨fun R hch => ?_, fun p hp => ?_⟩
  · rcases hch.2 with ⟨hnm, _⟩ | ⟨_, b, hbρ, hb, hR⟩
    · exact absurd hm hnm
    subst hR
    obtain ⟨m, hm2, hm3, hm4, -⟩ := exists_linearForm_eq_coords_div_coords_markedPoint hCo hMemConeIffSupportSubset hMarkedPointDecompOnSimplex hD hfull hm hbρ hb
    refine ⟨m, fun p hp => hm2 p (mem_filter.1 hp).2, fun p => ?_⟩
    simp only [SubdivisionStepData.chartRefinedPoints, mem_filter]
    constructor
    · rintro ⟨hA, hG⟩
      exact ⟨⟨hA, (hm4 p hG).1⟩, (hm4 p hG).2⟩
    · rintro ⟨⟨hA, hc⟩, he⟩
      exact ⟨hA, hm3 p hc he⟩
  · have hne := support_markedPoint_nonempty hCo hMemConeIffSupportSubset hD hρT hm
    obtain ⟨b, hbs, hbeq⟩ := exists_mem_eq_inf' hne (fun a => D.coords i p a / D.coords i (D.markedPoint i ρ) a)
    have hb : 0 < D.coords i (D.markedPoint i ρ) b := (mem_filter.1 hbs).2
    obtain ⟨hcoff, -, -⟩ := coords_support_and_repr_of_mem_finiteCone hCo hMemConeIffSupportSubset hD hρT (markedPoint_mem_finiteCone D i ρ)
    have hbρ : b ∈ ρ := by
      by_contra h
      rw [hcoff b h] at hb
      exact lt_irrefl _ hb
    have hch : D.IsChart i ρ (ρ.erase b) := ⟨hfull, Or.inr ⟨hm, b, hbρ, hb, rfl⟩⟩
    obtain ⟨m, -, hm3, -, hm1⟩ := exists_linearForm_eq_coords_div_coords_markedPoint hCo hMemConeIffSupportSubset hMarkedPointDecompOnSimplex hD hfull hm hbρ hb
    refine ⟨ρ.erase b, hch, finiteCone_refinedPoints_subset_of_marks hCo hMemConeIffSupportSubset hMarkedPointDecompOnSimplex hD hch hm (hm3 p hp ?_)⟩
    obtain ⟨hx1, -⟩ := hMarkedPointDecompOnSimplex n r D hD i ρ hρT p hp
    rw [hm1 p hp, hx1]
    unfold SubdivisionStepData.markedCoeffOn
    rw [dif_pos hne, hbeq]

end Desingularization.SemistableReduction.RationalConeComplexes
