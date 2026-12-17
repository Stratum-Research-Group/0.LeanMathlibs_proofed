import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MoveOfLevelMaps
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ResidueQuotientFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormSpannedByLevelField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
universe u

namespace Desingularization.SemistableReduction.LevelIdeals

theorem residueMapPreservesLargeFieldOfDefinition_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ResidueMapPreservesLargeFieldOfDefinition g.vE := by
  intro K K' _ _ _ _ ξ ρ hρ hξ K₀ hK₀
  obtain ⟨A, hA, p, hp, rfl⟩ := hξ
  obtain ⟨L₀, rfl⟩ := (fieldFormRange_iff_isLevel kk g K).2 K₀ hK₀
  obtain ⟨L₁, h01, H⟩ := fieldFormOfResidueQuotient kk g K K' L₀ A p hA.1 hp ρ hρ.1
  obtain ⟨LT, -, -, hFormContains⟩ := H L₁ le_rfl
  refine ⟨L₁.incl.fieldRange, (fieldFormRange_iff_isLevel kk g K).1 L₁, h01.2, ⟨(L₁.E : Set g.Eb), ?_⟩, ?_⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨y', rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨n, c, f, hc, hy⟩ := fieldFormSpannedByLevelField kk g K L₀ L₁ h01 y'
      rw [hy]
      refine sum_mem fun i _ => mul_mem
        (Subfield.subset_closure (Or.inr ⟨c i, hc i, rfl⟩))
        (Subfield.subset_closure (Or.inl ?_))
      exact RingHom.mem_fieldRange.2 ⟨f i, rfl⟩
    · rw [Subfield.closure_le]
      rintro x (hx | ⟨c, hc, rfl⟩)
      · exact h01.2 hx
      · exact RingHom.mem_fieldRange.2 (L₁.exists_inclusion_eq_algebraMap_of_mem_subfield c hc)
  · have hset : ρ '' {x : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p | (x : K) ∈ L₁.incl.fieldRange}
        = (LT.incl.fieldRange : Set K') := by
      ext z
      rw [SetLike.mem_coe, RingHom.mem_fieldRange]
      have h1 := hFormContains z
      rw [Set.mem_range] at h1
      rw [h1]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y₀, hy₀⟩ := RingHom.mem_fieldRange.1 hx
        refine ⟨⟨y₀, ?_⟩, congrArg ρ (Subtype.ext hy₀)⟩
        show L₁.incl y₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
        rw [hy₀]
        exact x.2
      · rintro ⟨y, rfl⟩
        exact ⟨L₁.restrictSubalgebraHom _ y, RingHom.mem_fieldRange.2 ⟨y, rfl⟩, rfl⟩
    rw [hset, Subfield.closure_eq]
    exact (fieldFormRange_iff_isLevel kk g K').1 LT

end Desingularization.SemistableReduction.LevelIdeals
