import Foliation.Curves.Local.BoundedCase.GoodChartStatements
import Foliation.Curves.Local.NormalModule.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem topRequirementReducesToFiniteSet (hB : TowerFieldsBasicFacts K F) (h4 : FiniteSetInBlockRingOfFine K F) (h5 : BlockRingHenselisationOverHenselianBase K F) (h7 : ChartRingsRegularHenselisation K F) :
    TopRequirementReducesToFiniteSet K F := by
  intro hstd T n z hn hTw h hh
  obtain ⟨hTm, hTK, hzK, -, -, hTw', htop⟩ := hTw
  have hT := hTm.1
  have hblk : IsBreadthBlock K (T.stageField F T.numBlocks) z := ((T.isTower_snoc_iff z F).1 hTw').2
  have hbase : IsBaseField F (T.stageField F T.numBlocks) :=
    ⟨NormalModule.relAlgClosure_tower_L F T T.numBlocks, (hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1,
      (hB.2.2.2.1 T hT T.numBlocks T.numBlocks le_rfl).2⟩
  have hclAdj : relAlgClosureAdjoin (T.stageField F T.numBlocks) (Set.range z) = algClosureInCompletion K := by
    rw [← T.L_snoc_succ z F]; exact htop
  obtain ⟨g0, -, rho0, hLF1⟩ := h4 (T.stageField F T.numBlocks) hbase z hblk {h}
    (by rw [hclAdj, Finset.coe_singleton, Set.singleton_subset_iff]; exact hh)
  refine ⟨rho0, fun zd hzd hρ => ?_⟩
  have hfine : IsFineForThresholds (T.stageField F T.numBlocks) z zd g0 rho0 :=
    fun t => ⟨fun hne => absurd (hTm.2.2 (z t) (hzK t)) hne, fun _ => hρ t⟩
  have hA : h ∈ blockHenselization F (T.stageField F T.numBlocks) z zd :=
    hLF1 zd hzd hfine (by simp)
  refine ⟨hA, ?_⟩
  obtain ⟨S, hSO, hS⟩ := (h5 (T.stageField F T.numBlocks) hbase z hblk zd hzd).2 h hA
  refine ⟨S, hSO, fun c hc hcl hSR => ?_⟩
  have h7c := (h7 (T.snoc z) hTw' c hc).2 T.numBlocks (by simp)
  have hBO : (c.stageRing T.numBlocks : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks) := by
    rw [← T.L_snoc_of_le z F T.numBlocks le_rfl]; exact h7c.1
  have hmem := hS (c.stageRing T.numBlocks) hBO h7c.2.1 h7c.2.2.2.2.2.2.1 hSR
  rw [c.R_snoc_J, c.restrict_R_of_le T.numBlocks le_rfl, hcl]
  exact hmem

end Foliation.Curves.Local.BoundedCase
