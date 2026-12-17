import Foliation.Curves.GlobalStep.CompactUnionStructureStatements

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem separatingFunctionsForCompactUnion_of_idealValueContinuousOnCompactSpace_rationalFunctionLatticeDense_rationalFunctionsContinuousBounded (h2 : IdealValueContinuousOnCompactSpace.{u}) (h5 : RationalFunctionLatticeDense.{u}) (hd5 : RationalFunctionsContinuousBounded.{u}) : SeparatingFunctionsForCompactUnion.{u} := by
  intro k K _ _ _ _ D X W β hX hF Kc₀ Kc₁ hK₀ hK₁ W₀ V₀ W₁ V₁ hs₀ hs₁
  obtain ⟨-, hcpt, hT2, -⟩ := h2 k K D X W β hX hF
  obtain ⟨-, -, -, -, hdense⟩ := h5 k K D X W β hX hF
  obtain ⟨hcont, -, -, -⟩ := hd5 k K D X W β hX hF
  have := hcpt
  have := hT2
  have hKc : IsCompact (Kc₀ ∪ Kc₁) := hK₀.union hK₁
  have hI₀ : Kc₀ ⊆ interiorTube W β V₀ := subset_interior_iff_mem_nhdsSet.2 hs₀.2.2
  have hI₁ : Kc₁ ⊆ interiorTube W β V₁ := subset_interior_iff_mem_nhdsSet.2 hs₁.2.2
  have hA : IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) := hKc.diff isOpen_interior
  have hB : IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀) := hKc.diff isOpen_interior
  have hdisj : Disjoint ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀) := by
    rw [Set.disjoint_left]
    rintro w ⟨hw, hw1⟩ ⟨-, hw0⟩
    rcases hw with h | h
    · exact hw0 (hI₀ h)
    · exact hw1 (hI₁ h)
  refine ⟨⟨hI₀, hI₁, hA, hB, hdisj⟩, ?_, ?_⟩
  · obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hA.isClosed hB.isClosed hdisj
    obtain ⟨ψ, hψ, hψf⟩ := hdense (fun w => 8 * f w - 1 / 2) (by fun_prop) (1 / 4) (by norm_num)
    refine ⟨ψ, hψ, fun w hw => ?_, fun w hw => ?_⟩
    · have h := hψf w
      have h0 : f w = 0 := hf0 hw
      rw [h0, abs_lt] at h
      linarith [h.1, h.2]
    · have h := hψf w
      have h1 : f w = 1 := hf1 hw
      rw [h1, abs_lt] at h
      linarith [h.1, h.2]
  · intro ψ hψ hneg hbig
    have hc : Continuous ψ := hcont ψ hψ
    have hclosed : IsClosed {w | 0 ≤ ψ w ∧ ψ w ≤ 7} :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hmidc : IsCompact ((Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 7}) := hKc.inter_right hclosed
    have hmid : (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ 7} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁ := by
      rintro w ⟨hw, h0, h7⟩
      refine ⟨?_, ?_⟩
      · by_contra hn
        have := hbig w ⟨hw, hn⟩
        linarith
      · by_contra hn
        have := hneg w ⟨hw, hn⟩
        linarith
    refine ⟨hmidc, hmid, ?_⟩
    have hUo : IsOpen (interiorTube W β V₀ ∩ interiorTube W β V₁) := isOpen_interior.inter isOpen_interior
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hmidc.isClosed hUo.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 hmid)
    obtain ⟨χ, hχ, hχf⟩ := hdense (fun w => 1 / 2 - f w) (by fun_prop) (1 / 4) (by norm_num)
    refine ⟨χ, hχ, fun w hw => ?_, fun w hw => ?_⟩
    · have h := hχf w
      have h0 : f w = 0 := hf0 hw
      rw [h0, abs_lt] at h
      linarith [h.1, h.2]
    · by_contra hn
      have h := hχf w
      have h1 : f w = 1 := hf1 hn
      rw [h1, abs_lt] at h
      have hw' : 0 ≤ χ w := hw
      linarith [h.1, h.2]

end Foliation.Curves.GlobalStep
