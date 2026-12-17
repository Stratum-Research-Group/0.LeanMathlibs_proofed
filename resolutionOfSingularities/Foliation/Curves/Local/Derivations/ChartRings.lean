import Foliation.Curves.Local.Derivations.ChartAlgebraicity

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem c1L7 (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F)
    (hE2a : HenselizationInIsHenselizationOfNormal K) (hE2d : HenselizationInPolynomialRegularLocal K) (hE2e : HenselizationInUnionAbsorbs K) (hL5 : BlockRingHenselisationOverHenselianBase K F) : ChartRingsRegularHenselisation K F := by
  haveI := h.1.2.1
  have hF := h.2
  intro T hT c hc
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · obtain ⟨hsub, hHens, -, -, -, -, hIC, -⟩ := c.R_isRegularLocalHenselisation h hL1 hE2a hE2d hE2e hT hc j.val j.isLt.le
    rw [c.R_fin_succ j]
    exact ((hL5 (T.stageField F j) (isBaseField_L_of_isTower hF hT j) (T.generator j) (hT j) (c.blockData j) (hc.isBlockData j)).1
      (c.stageRing j) hsub hHens hIC).1
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      c.R_isRegularLocalHenselisation h hL1 hE2a hE2d hE2e hT hc j hj
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, c.isAlgebraic_R_of_mem_L hF hc j,
      fun p hp => c.exists_yy_eq_div hF hc j p hp⟩

end

end Foliation.Curves.Local.Derivations
