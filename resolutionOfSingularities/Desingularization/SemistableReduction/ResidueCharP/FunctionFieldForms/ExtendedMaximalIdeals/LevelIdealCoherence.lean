import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.VerticalBaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace LevelIdeal

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {F : Type u} [Field F] [Algebra k F]

theorem span_subset_span_of_le {A S : Subalgebra vk.integer F} (h : A ≤ S) {T : Set F} :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact mem_span_of_mem hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact mul_mem_span (h r.2) hx

theorem isUnitIn_pow {S : Subalgebra vk.integer F} {a : F} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a) (n : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (a ^ n) := by
  induction n with
  | zero => exact ⟨by simpa using S.one_mem, by simp, by simpa using S.one_mem⟩
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha
end

theorem span_idem {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {R : Subalgebra vk.integer K} (T : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  show (Submodule.span R (Submodule.span R T : Set K) : Set K) = _
  rw [Submodule.span_eq]; rfl

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isGeneratedOn_levelIdeal_of_not_mem_nonunitsIn {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K)
    {S0 : Subalgebra L.valuation.integer L.FormField} (hS0 : S0 ∈ s.𝒳) (hh : L.uniformizerForm ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S0) :
    ∃ A T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ S0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A (levelIdeal L J) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := specLocalization_valuation L
  obtain ⟨⟨cs, -, -, hch, h𝒳⟩, -⟩ := s.var
  have hS0' := hS0; rw [h𝒳] at hS0'
  obtain ⟨affineChart, hA0, hS0A0⟩ := Set.mem_iUnion₂.1 hS0'
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec affineChart ⊆ s.𝒳 := by
    rw [h𝒳]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA0
  have hpA0 : L.uniformizerForm ∈ affineChart := hB.mem_local.2 (fun R hR => uniformizerForm_mem_of_mem_model s (hsub hR))
  obtain ⟨hc', hsp⟩ := hB.away_chart (hch affineChart hA0) hpA0 (uniformizerForm_ne_zero L)
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S0 L.uniformizerForm := by
    by_contra h; exact hh ⟨uniformizerForm_mem_of_mem_model s hS0, h⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away affineChart L.uniformizerForm, {1}, hc', by rw [hsp]; exact ⟨hS0A0, hU⟩, Set.finite_singleton 1,
    ⟨Set.singleton_subset_iff.2 (Subalgebra.one_mem _), fun R hR => ?_⟩, 1, rfl, one_ne_zero⟩
  rw [hsp] at hR
  rw [levelIdeal_eq_of_uniformizerForm_not_mem_nonunitsIn L J (fun h => h.2 hR.2), span_one]

theorem exists_isGeneratedOn_levelIdeal_of_mem_nonunitsIn {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K)) (hLev : IsLocallyGeneratedAtLevel L X J)
    {S0 : Subalgebra L.valuation.integer L.FormField} (hS0 : S0 ∈ s.𝒳) (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S0) :
    ∃ A T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ S0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A (levelIdeal L J) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := specLocalization_valuation L
  obtain ⟨R0, hR0X, hR0v, rfl⟩ := exists_isVertical_eq_restrictSubalgebra_of_mem_model s hS0 hv
  have hPt0 := s.isPointDefinedOverForm_of_isVertical R0 hR0X hR0v
  obtain ⟨A, hAc, hAL, hAX, hR0A, T, hTf, hTA, hT⟩ := hLev R0 hR0X
  obtain ⟨hA'c, hA'𝒳⟩ := s.chart A hAc hAX hAL
  have hgen : ∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A), L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S' → levelIdeal L J S' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' T := by
    intro S' hS' hvS'
    obtain ⟨hRA, -, hRv, hRPt, hdn, -⟩ := baseChangePoint_mem_spec_and_isVertical s hAL hS' (hA'𝒳 hS') hvS'
    rw [levelIdeal_eq_restrictSet_baseChangePoint L J hvS', hT _ hRA, ← extendIdeal_span, hdn,
      formOfExtendedSubmoduleEq_of_integersSplit integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L (L.baseChangePoint S') (Or.inr ⟨hRv, hRPt⟩) _ (by rw [hdn]; exact span_span T)]
  obtain ⟨p0, hp0, rfl⟩ := hR0A
  have hS0A' := restrictSubalgebra_localizationAt_mem_spec hAL hp0
  have hspanJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0) (J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0)) = J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0) := by
    rw [hT _ ⟨p0, hp0, rfl⟩, span_idem]
  obtain ⟨M, hM⟩ := exists_pow_uniformizerForm_mem L hspanJ (hc _ hR0X (Submodule.subset_span rfl))
  have hM' : L.uniformizerForm ^ M ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0)) T := by
    rw [← hgen _ hS0A' hv, levelIdeal_eq_restrictSet_baseChangePoint L J hv, ← hPt0]; exact hM
  obtain ⟨b, hbA', hbU, hb⟩ := (hB.span_loc (hB.spec_iff.1 hS0A').2).1 hM'
  obtain ⟨hc'', hsp''⟩ := hB.away_chart hA'c hbA' hbU.2.1
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (L.restrictSubalgebra A) b, T, hc'', by rw [hsp'']; exact ⟨hS0A', hbU⟩, hTf,
    ⟨fun x hx => Algebra.subset_adjoin (Or.inl (hTA hx)), fun S' hS' => ?_⟩, ?_⟩
  · rw [hsp''] at hS'
    obtain ⟨hS'A', hbS'⟩ := hS'
    have hA'S' : L.restrictSubalgebra A ≤ S' := (hB.spec_iff.1 hS'A').2.1
    have hMS' : L.uniformizerForm ^ M ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S' T := by
      have h1 := span_subset_span_of_le hA'S' hb
      have h2 := mul_mem_span hbS'.2.2 h1
      rwa [← mul_assoc, inv_mul_cancel₀ hbS'.2.1, one_mul] at h2
    by_cases hvS' : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S'
    · exact hgen S' hS'A' hvS'
    · have hUS' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S' L.uniformizerForm := by
        by_contra h; exact hvS' ⟨uniformizerForm_mem_of_mem_model s (hA'𝒳 hS'A'), h⟩
      rw [levelIdeal_eq_of_uniformizerForm_not_mem_nonunitsIn L J hvS', span_eq_of_isUnitIn_mem (fun x hx => hA'S' (hTA hx)) (isUnitIn_pow hUS' M) hMS']
  · by_contra h
    push Not at h
    have hbot : Submodule.span (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p0)) T = ⊥ := Submodule.span_eq_bot.2 h
    have : L.uniformizerForm ^ M = 0 := by
      have := hM'; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at this; rw [hbot] at this; simpa using this
    exact pow_ne_zero M (uniformizerForm_ne_zero L) this

theorem isCoherentIdealSheaf_levelIdeal {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K)) (hLev : IsLocallyGeneratedAtLevel L X J) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 (levelIdeal L J) := by
  have hB := specLocalization_valuation L
  have hG := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties L.valuation hB
  apply Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isCoherentIdealSheaf_of_locally_finitely_generated hB hG (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties L.valuation hB hG)
  intro S hS
  by_cases hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S
  · exact exists_isGeneratedOn_levelIdeal_of_mem_nonunitsIn s hc hLev hS hv
  · exact exists_isGeneratedOn_levelIdeal_of_not_mem_nonunitsIn s J hS hv
end

end LevelIdeal
end Desingularization.SemistableReduction.LevelIdeals
