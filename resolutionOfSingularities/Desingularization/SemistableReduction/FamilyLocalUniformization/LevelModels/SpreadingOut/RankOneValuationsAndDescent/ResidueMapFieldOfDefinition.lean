import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MoveOfLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormOfResidueField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormEqBaseChange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem residueMapPreservesLargeFieldOfDefinition_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ResidueMapPreservesLargeFieldOfDefinition g.vE := by
  intro K K' _ _ _ _ ξ ρ hρ hξ K₀ hK₀
  obtain ⟨A, hA, p, hp, rfl⟩ := hξ
  obtain ⟨L₀, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence kk g K).2 K₀ hK₀
  obtain ⟨L₁, h01, H⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_form_of_residueField kk g K K' L₀ A p hA.1 hp ρ hρ.1
  obtain ⟨LT, -, -, hLevelMem⟩ := H L₁ le_rfl
  refine ⟨L₁.incl.fieldRange, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence kk g K).1 L₁, h01.2, ⟨(L₁.E : Set g.Eb), ?_⟩, ?_⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨y', rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨n, c, f, hc, hy⟩ := Desingularization.SemistableReduction.LevelSubrings.form_eq_baseChange_of_le kk g K L₀ L₁ h01 y'
      rw [hy]
      refine sum_mem fun i _ =>
        mul_mem (Subfield.subset_closure (Or.inr ⟨c i, hc i, rfl⟩))
          (Subfield.subset_closure (Or.inl ?_))
      exact RingHom.mem_fieldRange.2 ⟨f i, rfl⟩
    · rw [Subfield.closure_le]
      rintro x (hx | ⟨c, hc, rfl⟩)
      · exact h01.2 hx
      · exact RingHom.mem_fieldRange.2 (L₁.base c hc)
  · have hset : ρ '' {x : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p | (x : K) ∈ L₁.incl.fieldRange}
        = (LT.incl.fieldRange : Set K') := by
      ext z
      rw [SetLike.mem_coe, RingHom.mem_fieldRange]
      have h1 := hLevelMem z
      rw [Set.mem_range] at h1
      rw [h1]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y₀, hy₀⟩ := RingHom.mem_fieldRange.1 hx
        exact ⟨⟨y₀, by
          show L₁.incl y₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
          rw [hy₀]
          exact x.2⟩, congrArg ρ (Subtype.ext hy₀)⟩
      · rintro ⟨y, rfl⟩
        exact ⟨L₁.comapSubalgebraHom _ y, RingHom.mem_fieldRange.2 ⟨y, rfl⟩, rfl⟩
    rw [hset, Subfield.closure_eq]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence kk g K').1 LT

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
