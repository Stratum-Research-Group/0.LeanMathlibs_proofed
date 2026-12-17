import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.DegreeZeroComponent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' Kc : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {ι ι' : Type}

theorem coe_adjoin_range_eq_fieldRange (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K')
    (hc : IsPurelyTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = u b) :
    ((IntermediateField.adjoin i₁.fieldRange (Set.range u) : IntermediateField i₁.fieldRange K') : Set K') =
      (κ.fieldRange : Set K') := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (IntermediateField.adjoin i₁.fieldRange (Set.range u)).restrictScalars k := hx
    rw [IntermediateField.restrictScalars_adjoin] at hx'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hx'
    rintro y (hy | ⟨b, rfl⟩)
    · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact ⟨ic f, hκ1 f⟩
    · exact ⟨μ b, hκ2 b⟩
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ IntermediateField.adjoin k (Set.range ic ∪ Set.range μ) := by rw [hc.2]; trivial
    have h1 : κ y ∈ (IntermediateField.adjoin k (Set.range ic ∪ Set.range μ)).map κ := ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have h2 : (IntermediateField.adjoin k (κ '' (Set.range ic ∪ Set.range μ))) ≤
        (IntermediateField.adjoin i₁.fieldRange (Set.range u)).restrictScalars k := by
      rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
      rintro z ⟨z, (⟨f, rfl⟩ | ⟨b, rfl⟩), rfl⟩
      · refine IntermediateField.subset_adjoin _ _ (Or.inl ?_)
        rw [hκ1]; exact AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, (hκ2 b).symm⟩)
    exact h2 h1

theorem isPurelyTranscendentalBy_of_factor (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K') (w : ι' → K')
    (hc : IsPurelyTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = u b) (hall : IsPurelyTranscendentalBy i₁ (Sum.elim w u)) :
    IsPurelyTranscendentalBy κ w := by
  constructor
  · have h1 := (AlgebraicIndependent.sumElim_iff.1 hall.1).2
    rw [← IntermediateField.algebraicIndependent_adjoin_iff] at h1
    have e := coe_adjoin_range_eq_fieldRange ic μ i₁ κ u hc hκ1 hκ2
    let f : IntermediateField.adjoin i₁.fieldRange (Set.range u) →+* κ.fieldRange :=
      { toFun := fun x => ⟨x.1, by rw [← SetLike.mem_coe, ← e]; exact x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨⟨y.1, by rw [← SetLike.mem_coe, e]; exact y.2⟩, rfl⟩
    exact h1.ringHom_of_comp_eq f (RingHom.id K') hf Function.injective_id (by ext; rfl)
  · rw [eq_top_iff, ← hall.2, IntermediateField.adjoin_le_iff]
    rintro x (⟨f, rfl⟩ | ⟨a | b, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨ic f, hκ1 f⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨μ b, hκ2 b⟩)

theorem isGaussExtension_of_factor (hGE : GaussExtensionProperties vk) {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') (ic : K →ₐ[k] Kc) (μ : ι → Kc)
    (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (v : ι'' → K') (c : ι'' → ℝ) (η : SeminormPoint vk K) (ζ : SeminormPoint vk Kc) (η₁ : SeminormPoint vk K')
    (hc : IsPurelyTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (e (.inl b)))
    (hw : IsPurelyTranscendentalBy κ (fun a => v (e (.inr a)))) (hpos : ∀ a, 0 < c a)
    (hζ : IsGaussExtension ic μ (fun b => c (e (.inl b))) η ζ) (h1 : IsGaussExtension i₁ v c η η₁) :
    IsGaussExtension κ (fun a => v (e (.inr a))) (fun a => c (e (.inr a))) ζ η₁ := by
  have H := (hGE.trans (i := ic) (i' := κ) (v := μ) (v' := fun a => v (e (.inr a))) (v'' := v) (c'' := c) e (η := η) (η' := ζ) (η'' := η₁)
    hc hw (fun a => (hκ2 a).symm) (fun a => rfl) hpos).2 hζ
  have hcomp : κ.comp ic = i₁ := AlgHom.ext hκ1
  rw [hcomp] at H
  exact H.2 h1

theorem isPurelyTranscendentalBy_comp_equiv {ι ι' : Type} (i : K →ₐ[k] K') (w : ι → K') (e : ι' ≃ ι) (hw : IsPurelyTranscendentalBy i w) :
    IsPurelyTranscendentalBy i (w ∘ e) := by
  refine ⟨(algebraicIndependent_equiv e).2 hw.1, ?_⟩
  rw [← hw.2]; congr 2; exact (e.surjective.range_comp w)
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
