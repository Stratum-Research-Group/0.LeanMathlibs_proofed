import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.AdjoinLocalizationAtCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {ι ι' : Type}

theorem coe_adjoin_range_eq_fieldRange (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K')
    (hc : IsPureTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = u b) :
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

theorem isPureTranscendentalBy_of_sum_elim (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K') (w : ι' → K')
    (hc : IsPureTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = u b) (hall : IsPureTranscendentalBy i₁ (Sum.elim w u)) :
    IsPureTranscendentalBy κ w := by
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

theorem isGaussExtension_of_isGaussExtension_sum (hGE : GaussExtensionProperties k) {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') (ic : K →ₐ[k] Kc) (μ : ι → Kc)
    (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (v : ι'' → K') (c : ι'' → ℝ) (η : SeminormPoint k K) (ζ : SeminormPoint k Kc) (η₁ : SeminormPoint k K')
    (hc : IsPureTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (e (.inl b)))
    (hw : IsPureTranscendentalBy κ (fun a => v (e (.inr a)))) (hpos : ∀ a, 0 < c a)
    (hζ : IsGaussExtension ic μ (fun b => c (e (.inl b))) η ζ) (h1 : IsGaussExtension i₁ v c η η₁) :
    IsGaussExtension κ (fun a => v (e (.inr a))) (fun a => c (e (.inr a))) ζ η₁ := by
  have H := (hGE.trans (i := ic) (i' := κ) (v := μ) (v' := fun a => v (e (.inr a))) (v'' := v) (c'' := c) e
    (η := η) (η' := ζ) (η'' := η₁) hc hw (fun a => (hκ2 a).symm) (fun a => rfl) hpos).2 hζ
  have hcomp : κ.comp ic = i₁ := AlgHom.ext hκ1
  rw [hcomp] at H
  exact H.2 h1

theorem isPureTranscendentalBy_comp_equiv {ι ι' : Type} (i : K →ₐ[k] K') (w : ι → K') (e : ι' ≃ ι) (hw : IsPureTranscendentalBy i w) :
    IsPureTranscendentalBy i (w ∘ e) := by
  refine ⟨(algebraicIndependent_equiv e).2 hw.1, ?_⟩
  rw [← hw.2]; congr 2; exact (e.surjective.range_comp w)
end

section
variable {k : Type u} [Field k] {ι Γ : Type} (γ : Γ)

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
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isPureTranscendentalBy_and_isGaussExtension_of_ne (hGE : GaussExtensionProperties k) {A₀ Ac A₁ : LocalizedFrame k} {ι Γ : Type} [Fintype ι] [Fintype Γ] {ic : A₀.K →ₐ[k] Ac.K}
    {μ : ι → Ac.K} (hcc : IsCube A₀ Ac ic μ (fun _ => 1)) {i₁ : A₀.K →ₐ[k] A₁.K} {v : Γ × ι → A₁.K}
    (hc1 : IsCube A₀ A₁ i₁ v (fun _ => 1)) (γ : Γ) (κ : Ac.K →ₐ[k] A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = v (γ, b)) {c : Γ × ι → ℝ} (hpos : ∀ a, 0 < c a) {η : A₀.Point} {ζ : Ac.Point} {η₁ : A₁.Point}
    (hζ : IsGaussExtension ic μ (fun b => c (γ, b)) η ζ) (h1 : IsGaussExtension i₁ v c η η₁) :
    IsPureTranscendentalBy κ (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) ∧
      IsGaussExtension κ (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) (fun a => c a.1) ζ η₁ := by
  have hV1 : IsPureTranscendentalBy i₁ v := ⟨hc1.indep, hc1.gen⟩
  have hall : IsPureTranscendentalBy i₁ (Sum.elim (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) (fun b => v (γ, b))) := by
    have := isPureTranscendentalBy_comp_equiv i₁ v ((Equiv.sumComm _ _).trans (sumComplEquivProd γ)) hV1
    convert this using 1
    funext x; cases x <;> rfl
  have hw := isPureTranscendentalBy_of_sum_elim ic μ i₁ κ (fun b => v (γ, b)) _ ⟨hcc.indep, hcc.gen⟩ hκ1 hκ2 hall
  exact ⟨hw, isGaussExtension_of_isGaussExtension_sum hGE (sumComplEquivProd γ) ic μ i₁ κ v c η ζ η₁ ⟨hcc.indep, hcc.gen⟩ hκ1 hκ2 hw hpos hζ h1⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
