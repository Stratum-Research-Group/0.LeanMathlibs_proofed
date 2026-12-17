import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.AffineModelExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace GaussBaseField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

open Classical in
noncomputable def embeddingExtendByZero (Y : PushedValuationData X) (z : Ω) : Ω := if h : z ∈ K then restrictToBase Y ⟨z, h⟩ else 0

noncomputable def affineModelGenerators (X : ChartTower p K a FF ℓA) : Finset Ω :=
  Classical.choose (Classical.choose_spec X.C₃.aff).1.1

open Classical in
noncomputable def requiredChartElements (Y : PushedValuationData X) : Finset Ω :=
  (affineModelGenerators X).image (embeddingExtendByZero Y) ∪ Finset.univ.image (fun l => embeddingExtendByZero Y (X.C₃.x l)) ∪
    Finset.univ.image (fun l => embeddingExtendByZero Y (X.C₃.y l)) ∪ {embeddingExtendByZero Y ((X.ν₃ : K) : Ω) / Y.u} ∪ {embeddingExtendByZero Y X.C₃.x0}

theorem embeddingExtendByZero_eq_restrictToBase (Y : PushedValuationData X) {z : Ω} (h : z ∈ K) : embeddingExtendByZero Y z = restrictToBase Y ⟨z, h⟩ := by
  unfold embeddingExtendByZero; rw [dif_pos h]

theorem embeddingExtendByZero_mem_fieldRange (Y : PushedValuationData X) (z : Ω) : embeddingExtendByZero Y z ∈ Y.Q.fieldRange := by
  unfold embeddingExtendByZero; split_ifs with h
  · exact restrictToBase_mem_fieldRange Y _
  · exact zero_mem _

theorem var_mem_fieldRange (Y : PushedValuationData X) : Y.u ∈ Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨Y.u, var_mem_adjoinParams Y⟩, Y.Q_u _ rfl⟩

open Classical in
theorem mem_adjoinParams_of_mem_union_requiredChartElements (Y : PushedValuationData X) {m : ℕ} (b : Fin m → Ω) :
    ∀ ψ ∈ requiredChartElements Y ∪ insert Y.u (Finset.univ.image b), ψ ∈ adjoinParams Y.Q.fieldRange b := by
  intro ψ hψ
  have hle : Y.Q.fieldRange ≤ adjoinParams Y.Q.fieldRange b := le_sup_left
  simp only [requiredChartElements, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hψ
  rcases hψ with ((((⟨z, -, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | rfl) | rfl) | (rfl | ⟨i, rfl⟩)
  · exact hle (embeddingExtendByZero_mem_fieldRange Y z)
  · exact hle (embeddingExtendByZero_mem_fieldRange Y _)
  · exact hle (embeddingExtendByZero_mem_fieldRange Y _)
  · exact div_mem (hle (embeddingExtendByZero_mem_fieldRange Y _)) (hle (var_mem_fieldRange Y))
  · exact hle (embeddingExtendByZero_mem_fieldRange Y _)
  · exact hle (var_mem_fieldRange Y)
  · exact apply_mem_adjoinParams _ b i

section
variable {L' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L')

theorem isGroundMaximalIdealMultiple_zero : C.IsGroundMaximalIdealMultiple 0 := C.isGroundMaximalIdealMultiple_zero

theorem adjoin_affineModelGenerators (X : ChartTower p K a FF ℓA) :
    Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (affineModelGenerators X : Set Ω) = Classical.choose X.C₃.aff :=
  Classical.choose_spec (Classical.choose_spec X.C₃.aff).1.1

theorem embeddingExtendByZero_mem_requiredChartElements (Y : PushedValuationData X) {z : Ω} (hz : z ∈ affineModelGenerators X) : embeddingExtendByZero Y z ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ hz))))

theorem boundaryCoord_mem_requiredChartElements (Y : PushedValuationData X) (l : Fin X.C₃.r) : embeddingExtendByZero Y (X.C₃.x l) ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))

theorem interiorCoord_mem_requiredChartElements (Y : PushedValuationData X) (l : Fin X.C₃.c) : embeddingExtendByZero Y (X.C₃.y l) ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ l))))

theorem thirdScale_div_var_mem_requiredChartElements (Y : PushedValuationData X) : embeddingExtendByZero Y ((X.ν₃ : K) : Ω) / Y.u ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))

theorem complementCoord_mem_requiredChartElements (Y : PushedValuationData X) : embeddingExtendByZero Y X.C₃.x0 ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem restrictToBase_mem_ring_of_isAdaptedMonomial [CompleteSpace Ω] (Y : PushedValuationData X) (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → restrictToBase Y z ∈ C.R := by
  have hsp := Classical.choose_spec X.C₃.aff
  refine restrictToBase_mem_ring_of_generators C Y (Classical.choose X.C₃.aff) hsp.2 (affineModelGenerators X) (adjoin_affineModelGenerators X) ?_
  intro z hz hzK
  have hzB : z ∈ Classical.choose X.C₃.aff := by
    rw [← adjoin_affineModelGenerators X]; exact Algebra.subset_adjoin hz
  have hzR : z ∈ X.C₃.R := by
    rw [← SetLike.mem_coe, hsp.2]; exact ⟨z, hzB, 1, one_mem _, by simp, by simp⟩
  have hm := embeddingExtendByZero_mem_requiredChartElements Y hz
  rw [embeddingExtendByZero_eq_restrictToBase Y hzK] at hm
  by_cases h0 : restrictToBase Y ⟨z, hzK⟩ = 0
  · rw [h0]; exact zero_mem _
  · exact (hS _ hm h0).2.1 (norm_restrictToBase_le_one Y ⟨z, hzK⟩ hzR)

theorem restrictToBase_boundaryCoord_of_isAdaptedMonomial [CompleteSpace Ω] (Y : PushedValuationData X) (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ) (l : Fin X.C₃.r) :
    C.IsGroundMaximalIdealMultiple (restrictToBase Y ⟨X.C₃.x l, boundaryCoord_mem l⟩) ∧ C.IsMonomial (restrictToBase Y ⟨X.C₃.x l, boundaryCoord_mem l⟩) := by
  have hm := boundaryCoord_mem_requiredChartElements Y l
  rw [embeddingExtendByZero_eq_restrictToBase Y (boundaryCoord_mem l)] at hm
  have h0 : restrictToBase Y ⟨X.C₃.x l, boundaryCoord_mem l⟩ ≠ 0 := restrictToBase_ne_zero Y _ (X.C₃.valIndep.1 l)
  have hlt : ‖X.C₃.x l‖ < 1 := by
    have := (X.C₃.x_mem l).2
    have h2 : ‖X.C₃.x l‖₊ < 1 := this
    exact_mod_cast h2
  refine ⟨(hS _ hm h0).2.2 ?_, (hS _ hm h0).1⟩
  have := norm_restrictToBase_lt_one Y ⟨X.C₃.x l, boundaryCoord_mem l⟩ (X.C₃.x_mem l).1 hlt
  show ‖restrictToBase Y ⟨X.C₃.x l, boundaryCoord_mem l⟩‖₊ < 1
  exact_mod_cast this

theorem restrictToBase_complementCoord_of_isAdaptedMonomial [CompleteSpace Ω] (Y : PushedValuationData X) (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ) :
    C.IsGroundMaximalIdealMultiple (restrictToBase Y ⟨X.C₃.x0, complementCoord_mem⟩) := by
  have hm := complementCoord_mem_requiredChartElements Y
  rw [embeddingExtendByZero_eq_restrictToBase Y complementCoord_mem] at hm
  by_cases h0 : restrictToBase Y ⟨X.C₃.x0, complementCoord_mem⟩ = 0
  · rw [h0]; exact isGroundMaximalIdealMultiple_zero C
  have hlt : ‖X.C₃.x0‖ < 1 := by
    have := X.C₃.x0_mem.2
    have h2 : ‖X.C₃.x0‖₊ < 1 := this
    exact_mod_cast h2
  refine (hS _ hm h0).2.2 ?_
  have := norm_restrictToBase_lt_one Y ⟨X.C₃.x0, complementCoord_mem⟩ X.C₃.x0_mem.1 hlt
  show ‖restrictToBase Y ⟨X.C₃.x0, complementCoord_mem⟩‖₊ < 1
  exact_mod_cast this

theorem restrictToBase_interiorCoord_of_isAdaptedMonomial [CompleteSpace Ω] (Y : PushedValuationData X) (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ) (l : Fin X.C₃.c) :
    C.IsGroundMaximalIdealMultiple (restrictToBase Y ⟨X.C₃.y l, interiorCoord_mem l⟩) := by
  have hm := interiorCoord_mem_requiredChartElements Y l
  rw [embeddingExtendByZero_eq_restrictToBase Y (interiorCoord_mem l)] at hm
  by_cases h0 : restrictToBase Y ⟨X.C₃.y l, interiorCoord_mem l⟩ = 0
  · rw [h0]; exact isGroundMaximalIdealMultiple_zero C
  have hlt : ‖X.C₃.y l‖ < 1 := by
    have := (X.C₃.y_mem l).2
    have h2 : ‖X.C₃.y l‖₊ < 1 := this
    exact_mod_cast h2
  refine (hS _ hm h0).2.2 ?_
  have := norm_restrictToBase_lt_one Y ⟨X.C₃.y l, interiorCoord_mem l⟩ (X.C₃.y_mem l).1 hlt
  show ‖restrictToBase Y ⟨X.C₃.y l, interiorCoord_mem l⟩‖₊ < 1
  exact_mod_cast this

end

theorem extension_maps_thirdChart_of_isAdaptedMonomial [CompleteSpace Ω] (Y : PushedValuationData X) {m : ℕ} {bZ : Fin m → Ω}
    (Qb : adjoinParams (adjoinParams K ![Y.u]) bZ →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) bZ), (f : Ω) = f' → Qb f' = Y.Q f)
    {L' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L') (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ) :
    (∀ f : adjoinParams (adjoinParams K ![Y.u]) bZ, (f : Ω) ∈ X.C₃.R → Qb f ∈ C.R ∧ (‖(f : Ω)‖ < 1 → C.IsGroundMaximalIdealMultiple (Qb f)) ∧
      (X.C₃.IsMonomial (f : Ω) → C.IsMonomial (Qb f))) ∧
    (∀ f : adjoinParams (adjoinParams K ![Y.u]) bZ, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → C.IsGroundMaximalIdealMultiple (Qb f)) := by
  have hR := restrictToBase_mem_ring_of_isAdaptedMonomial C Y hS
  have hx := restrictToBase_boundaryCoord_of_isAdaptedMonomial C Y hS
  have hy := restrictToBase_interiorCoord_of_isAdaptedMonomial C Y hS
  have hQK : ∀ (z : K) (f : adjoinParams (adjoinParams K ![Y.u]) bZ), (f : Ω) = z → Qb f = restrictToBase Y z := by
    intro z f hf
    rw [restrictToBase_apply]
    exact hQ _ _ (by rw [IntermediateField.coe_inclusion]; exact hf.symm)
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · have hfK := mem_of_mem_thirdChart_ring hf
    rw [hQK ⟨f, hfK⟩ f rfl]
    exact ⟨hR _ hf, fun h1 => restrictToBase_isGroundMaximalIdealMultiple C Y hR (restrictToBase_complementCoord_of_isAdaptedMonomial C Y hS) (fun l => (hx l).1) hy _ hf h1,
      fun hm => restrictToBase_isMonomial C Y hR (fun l => (hx l).2) _ hm⟩
  · set ν : Ω := ((X.ν₃ : K) : Ω) with hνdef
    have hνK : ν ∈ K := (X.ν₃ : K).2
    have hνR : ν ∈ X.C₃.R := X.ν₃.2
    have hν' : ν ∈ adjoinParams (adjoinParams K ![Y.u]) bZ :=
      (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) bZ) ((le_sup_left : K ≤ adjoinParams K ![Y.u]) hνK)
    have hu' : Y.u ∈ adjoinParams (adjoinParams K ![Y.u]) bZ :=
      (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) bZ) (var_mem_adjoinParams Y)
    have hfe : f = ⟨ν, hν'⟩ / ⟨Y.u, hu'⟩ := Subtype.ext (by rw [hf]; rfl)
    have e1 : Qb ⟨ν, hν'⟩ = restrictToBase Y ⟨ν, hνK⟩ := hQK ⟨ν, hνK⟩ _ rfl
    have e2 : Qb ⟨Y.u, hu'⟩ = Y.u := by
      rw [hQ ⟨Y.u, var_mem_adjoinParams Y⟩ _ rfl]; exact Y.Q_u _ rfl
    have e3 : Qb f = embeddingExtendByZero Y ν / Y.u := by
      rw [hfe, map_div₀, e1, e2, embeddingExtendByZero_eq_restrictToBase Y hνK]
    rw [e3]
    by_cases h0 : embeddingExtendByZero Y ν / Y.u = 0
    · rw [h0]; exact isGroundMaximalIdealMultiple_zero C
    refine (hS _ (thirdScale_div_var_mem_requiredChartElements Y) h0).2.2 ?_
    have hmono : X.C₃.IsMonomial ν := (X.h₃ true).mono
    have hn : ‖restrictToBase Y ⟨ν, hνK⟩‖ = ‖ν‖ := norm_restrictToBase_eq_of_isMonomial Y ⟨ν, hνK⟩ hνR hmono
    have hn' : ‖restrictToBase Y ⟨ν, hνK⟩‖₊ = ‖ν‖₊ := Subtype.ext hn
    have hu := (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1
    have hlt : ‖ν‖₊ < Y.ru := by
      have h1 : X.ρ * ‖ν‖₊ ≤ 1 := X.ν_le.2.1
      have h2 : 1 < X.ρ * Y.ru := Y.ru_gt
      exact lt_of_mul_lt_mul_left (h1.trans_lt h2) (zero_le : (0 : ℝ≥0) ≤ X.ρ)
    show ‖embeddingExtendByZero Y ν / Y.u‖₊ < 1
    rw [nnnorm_div, embeddingExtendByZero_eq_restrictToBase Y hνK, hn', hu]
    exact (div_lt_one Y.ru_pos).2 hlt

end GaussBaseField
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
