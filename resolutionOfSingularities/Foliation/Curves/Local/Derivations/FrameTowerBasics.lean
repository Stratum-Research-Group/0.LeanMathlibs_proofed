import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem towerFieldsBasicFacts (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : TowerFieldsBasicFacts K F := by
  have hF : F.IsMonomialFrame := h.2
  refine ⟨fun γ hγ => xpow_mem_frameFieldAlgClosure hF hγ, residueCoordAlgClosure_le_frameFieldAlgClosure, frameFieldAlgClosure_le_Ka hF, ?_, ?_⟩
  · intro T hT j j' hjj'
    exact ⟨T.L_mono F hjj', T.L_le_Ka hF hT j'⟩
  · intro T _ c hc p
    have hd := hc.isBlockData p.1 p.2
    have ha : c.center p ∈ T.stageField F p.1.val := hd.1
    have hrho : c.radius p ∈ divisibleValueGroup K := hd.2.1
    have hu : c.normalizedCoord p ∈ T.stageField F (p.1.val + 1) := by
      unfold TowerChart.normalizedCoord
      refine div_mem (sub_mem ?_ (T.L_le_succ F _ ha)) ?_
      · exact T.y_mem_L_succ F p.1 p.2
      · exact T.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hrho)
    exact ⟨ha, hu, T.L_mono F p.1.isLt hu⟩

end Foliation.Curves.Local.Derivations
