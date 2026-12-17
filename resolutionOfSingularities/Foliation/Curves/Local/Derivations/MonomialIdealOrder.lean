import Foliation.Curves.Local.Derivations.BaseChartMonomials
import Foliation.Curves.Local.Derivations.ChartCoordinates

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem TowerChart.chartRing_le_chartRing_succ [IsUltrametricDist Ω] (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro a ha
  by_cases hj : j < T.numBlocks
  · simp only [stageRing, dif_pos hj]
    exact subset_henselizationIn' _ (Or.inl ha)
  · simp only [stageRing, dif_neg hj]; exact ha

theorem TowerChart.chartRing_monotone [IsUltrametricDist Ω] (c : TowerChart F T) : Monotone c.stageRing :=
  monotone_nat_of_le_succ c.chartRing_le_chartRing_succ

theorem chartMonomialDivisibilityIff (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F)
    (hL7 : ChartRingsRegularHenselisation K F) : ChartMonomialDivisibilityIff K F := by
  haveI := h.1.2.1
  have hF := h.2
  intro T hT c hc N N' hN hN'
  have hb := hc.isBaseChart
  have hNG : N ∈ divisibleValueGroup K := BaseChart.lat_le_divisibleValueGroup hb hN
  have hN'G : N' ∈ divisibleValueGroup K := BaseChart.lat_le_divisibleValueGroup hb hN'
  have hsubG : N - N' ∈ divisibleValueGroup K := Submodule.sub_mem _ hNG hN'G
  constructor
  · intro H
    refine ⟨hN, hN', ?_⟩
    have h1 : F.valuePow (-N) * F.valuePow N ∈ c.stageRing T.numBlocks := by
      rw [xpow_neg_mul hF hNG]; exact Subalgebra.one_mem _
    have h2 := H _ h1
    rw [← hF.valuePow_add _ (Submodule.neg_mem _ hN'G) _ hNG, show -N' + N = N - N' by ring] at h2
    have hκ1 : ∀ a ∈ c.residueField, a ≠ 0 → ‖a‖ = 1 := fun a ha ha0 => hL1.1 a (hb.residueField_le ha) ha0
    have hH := ((hL7 T hT c hc).2 T.numBlocks le_rfl).2.2.1
    have hind := c.algebraicIndependent_coordinates h hL1 hT hc T.numBlocks le_rfl
    have hcl := exponent_mem_closure_of_xpow_mem_henselisation hF c.toBaseChart hb hκ1 (fun p : {p : T.Index // p.1.val < T.numBlocks} => c.normalizedCoord p.1)
      (fun p => c.norm_u_lt_one hF hc p.1) hind _
      (by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
      (c.stageRing T.numBlocks) hH hsubG h2
    exact xpow_mem_baseRing_of_mem_exponent_closure hF c.toBaseChart hb hcl
  · rintro ⟨-, -, hm⟩ x hx
    have e : F.valuePow (-N') = F.valuePow (N - N') * F.valuePow (-N) := by
      rw [← hF.valuePow_add _ hsubG _ (Submodule.neg_mem _ hNG)]; congr 1; ring
    rw [e, mul_assoc]
    exact Subalgebra.mul_mem _ (c.chartRing_monotone (Nat.zero_le _) hm) hx

end

end Foliation.Curves.Local.Derivations
