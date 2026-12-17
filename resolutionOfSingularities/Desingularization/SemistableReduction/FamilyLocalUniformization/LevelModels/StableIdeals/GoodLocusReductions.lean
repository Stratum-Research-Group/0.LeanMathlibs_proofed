import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ValuativeCenter
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

universe u

variable {kk : Type u} [Field kk]

theorem existsStableIdealOfGoodLocus_of_goodAndSemistableLociOpen (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (h : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.GoodAndSemistableLociOpen g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStableIdealOfGoodLocus g :=
  fun A => (h A).1

theorem existsCenterOnBlowup_of_modelProperties (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCenterOnNormalizedBlowup g :=
  fun A s hs _ hz => (hM.centre (W := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s) ⟨s, hs.1, rfl⟩ hz.1).exists

theorem unitIdealDetectedAtGoodCenter_of_principalizationRelation (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE)
    (hPrincipalizationRelationProps : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BoundsUnitIdealOfHasLogCoordinates g := by
  intro A s hs z hz R hR hc hg
  have hone : A.IsStableIdeal A.unitIdeal := (hPrincipalizationRelationProps A z hz s s s hs hs hs).2.2.2.2.2.2.1
  refine (hPrincipalizationRelationProps A z hz s s A.unitIdeal hs hs hone).2.2.2.1 R ⟨hR, hc⟩ hg ⟨1, ?_⟩
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var A.F.var hs.1.1).2.1.1 R hR
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R A.K) : Set A.K) ⊆
      (Submodule.span R {1} : Submodule R A.K)
    refine Submodule.span_le.2 ?_
    rintro f ⟨R₁, -, hd₁, hf⟩
    have hfR : f ∈ R := hd₁.1 hf
    exact Submodule.mem_span_singleton.2
      ⟨⟨f, hfR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · show ((Submodule.span R {1} : Submodule R A.K) : Set A.K) ⊆
      (Submodule.span R _ : Submodule R A.K)
    refine Submodule.span_mono ?_
    rintro f rfl
    exact ⟨R₀, hR₀, hd, R₀.one_mem⟩

theorem goodLocusIsVariety_of_goodLocusIsOpen (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hGO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.GoodLocusIsOpen g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusIsVariety g := by
  intro A
  obtain ⟨⟨s, -, ⟨A₀, hA₀⟩, hch, -⟩, -⟩ := A.F.var
  have hc := hch A₀ hA₀
  refine ⟨?_, Desingularization.SemistableReduction.LevelSubrings.existsForm kk g A.K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g A.K A₀ hc.1 hc.2.1), ?_⟩
  · obtain ⟨t, ht⟩ := hc.1
    refine ⟨t, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hc.2.1 x
    have hsub : ∀ y ∈ A₀, y ∈ IntermediateField.adjoin g.Eb (t : Set A.K) := by
      intro y hy
      rw [← ht] at hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy => exact IntermediateField.subset_adjoin _ _ hy
      | algebraMap r =>
        exact (IntermediateField.adjoin g.Eb (t : Set A.K)).algebraMap_mem (r : g.Eb)
      | add y z _ _ hy hz => exact add_mem hy hz
      | mul y z _ _ hy hz => exact mul_mem hy hz
    exact div_mem (hsub a ha) (hsub b hb)
  · have hset : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A = {R ∈ A.F.X | HasLogCoordinates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) R} := by
      ext R
      constructor
      · rintro ⟨hR, hg⟩
        refine ⟨hR, ?_⟩
        unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at hg ⊢
        rw [hI.pull_self A.F.var A.F.idl hR]
        exact hg
      · rintro ⟨hR, hg⟩
        refine ⟨hR, ?_⟩
        unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at hg ⊢
        rw [hI.pull_self A.F.var A.F.idl hR] at hg
        exact hg
    have hop := (hGO A.K A.j A.F A.F.X (hM.self A.F).1).1
    rw [← hset] at hop
    refine hV.openVar A.K _ A.F.X A.F.var hop
      ⟨⊤, hV.top A.F.var, A.F.reg ⊤ (hV.top A.F.var) ?_⟩
    rw [A.F.const ⊤ (hV.top A.F.var)]
    have hne : algebraMap g.Eb A.K A.F.ϖ ≠ 0 := by
      intro h0
      have h1 : A.F.ϖ = 0 := (map_eq_zero _).1 h0
      have := A.F.nrm
      rw [h1, map_zero] at this
      simp at this
      exact (Real.exp_pos _).ne this
    have hs := Submodule.smul_mem
      (Submodule.span (⊤ : Subalgebra g.vE.integer A.K) {algebraMap g.Eb A.K A.F.ϖ})
      (⟨(algebraMap g.Eb A.K A.F.ϖ)⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra g.vE.integer A.K))
      (Submodule.subset_span rfl)
    rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hne] at hs
    exact hs

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
