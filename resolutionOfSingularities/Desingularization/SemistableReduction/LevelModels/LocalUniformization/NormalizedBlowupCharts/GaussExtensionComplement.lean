import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalAdjoinLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' Kc : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {ι ι' : Type}

theorem coe_adjoin_fieldRange_eq_fieldRange (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K')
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

theorem isPurelyTranscendentalBy_of_sum_elim (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K') (w : ι' → K')
    (hc : IsPurelyTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = u b) (hall : IsPurelyTranscendentalBy i₁ (Sum.elim w u)) :
    IsPurelyTranscendentalBy κ w := by
  constructor
  · have h1 := (AlgebraicIndependent.sumElim_iff.1 hall.1).2
    rw [← IntermediateField.algebraicIndependent_adjoin_iff] at h1
    have e := coe_adjoin_fieldRange_eq_fieldRange ic μ i₁ κ u hc hκ1 hκ2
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

theorem isGaussExtension_of_sum_equiv (hGE : GaussExtensionProperties vk) {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') (ic : K →ₐ[k] Kc) (μ : ι → Kc)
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
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {ι Γ : Type} (γ : Γ)

noncomputable def sumComplEquivProd : ι ⊕ {x : Γ × ι // ¬ x.1 = γ} ≃ Γ × ι := by
  classical
  exact { toFun := Sum.elim (fun b => (γ, b)) Subtype.val
          invFun := fun x => if h : x.1 = γ then Sum.inl x.2 else Sum.inr ⟨x, h⟩
          left_inv := by
            rintro (b | ⟨x, h⟩)
            · simp
            · simp [h]
          right_inv := by rintro ⟨g, b⟩; by_cases h : g = γ <;> simp [h] }

@[simp] theorem sumComplEquivProd_inl (b : ι) : sumComplEquivProd γ (Sum.inl b) = (γ, b) := rfl
@[simp] theorem sumComplEquivProd_inr (x : {x : Γ × ι // ¬ x.1 = γ}) : sumComplEquivProd γ (Sum.inr x) = x.1 := rfl
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isPurelyTranscendentalBy_and_isGaussExtension_compl (hGE : GaussExtensionProperties vk) {A₀ Ac A₁ : LocalizedFrame vk} {ι Γ : Type} [Fintype ι] [Fintype Γ] {ic : A₀.K →ₐ[k] Ac.K}
    {μ : ι → Ac.K} (hcc : IsCube A₀ Ac ic μ (fun _ => 1)) {i₁ : A₀.K →ₐ[k] A₁.K} {v : Γ × ι → A₁.K}
    (hc1 : IsCube A₀ A₁ i₁ v (fun _ => 1)) (γ : Γ) (κ : Ac.K →ₐ[k] A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = v (γ, b)) {c : Γ × ι → ℝ} (hpos : ∀ a, 0 < c a) {η : A₀.Point} {ζ : Ac.Point} {η₁ : A₁.Point}
    (hζ : IsGaussExtension ic μ (fun b => c (γ, b)) η ζ) (h1 : IsGaussExtension i₁ v c η η₁) :
    IsPurelyTranscendentalBy κ (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) ∧
      IsGaussExtension κ (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) (fun a => c a.1) ζ η₁ := by
  have hV1 : IsPurelyTranscendentalBy i₁ v := ⟨hc1.indep, hc1.gen⟩
  have hall : IsPurelyTranscendentalBy i₁ (Sum.elim (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) (fun b => v (γ, b))) := by
    have := isPurelyTranscendentalBy_comp_equiv i₁ v ((Equiv.sumComm _ _).trans (sumComplEquivProd γ)) hV1
    convert this using 1
    funext x; cases x <;> rfl
  have hw := isPurelyTranscendentalBy_of_sum_elim ic μ i₁ κ (fun b => v (γ, b)) _ ⟨hcc.indep, hcc.gen⟩ hκ1 hκ2 hall
  exact ⟨hw, isGaussExtension_of_sum_equiv hGE (sumComplEquivProd γ) ic μ i₁ κ v c η ζ η₁ ⟨hcc.indep, hcc.gen⟩ hκ1 hκ2 hw hpos hζ h1⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
