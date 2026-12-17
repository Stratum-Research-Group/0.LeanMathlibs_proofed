import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.LyingOverAndGradedCenters
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

theorem exceptionalGenerators_eq_image (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R' : Subalgebra k L} {RY : Subalgebra k K} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hRY : RY ∈ Y)
    (ho : LiesOver F.embedding R' RY) :
    {h | ∃ R ∈ Y, LiesOver F.embedding R' R ∧ ∃ g ∈ I R, h = F.embedding g / F.gradingElement} = (fun g => F.embedding g / F.gradingElement) '' I RY := by
  ext h
  constructor
  · rintro ⟨R, hR, hRo, g, hg, rfl⟩
    have hReq : R = RY := eq_of_over_of_over F.embedding hY hl hR hRY hRo ho
    exact ⟨g, hReq ▸ hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨RY, hRY, ho, g, hg, rfl⟩

theorem mem_exceptionalIdeal {R' : Subalgebra k L} {f : L} :
    f ∈ twistedIdeal F.embedding F.gradingElement Y I R' ↔ f ∈ R' ∧ f ∈ _root_.Desingularization.LogRegularModels.spanIn R' ({F.gradingElement} ∪
      {h | ∃ R ∈ Y, LiesOver F.embedding R' R ∧ ∃ g ∈ I R, h = F.embedding g / F.gradingElement}) := by
  exact Iff.rfl

theorem coordinate_mem_or_inv_mem {R' : Subalgebra k L} (h : R' ∈ blowupOfProduct F.embedding F.gradingElement Y I) : F.gradingElement ∈ R' ∨ F.gradingElement⁻¹ ∈ R' := by
  have h' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup
      (productWithProjectiveLine F.embedding F.gradingElement Y)
      (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) fun _ => oneIdeal) := h
  obtain ⟨_, R₀, hR₀, _, _, _, _, hdom⟩ := mem_normalizedBlowup_spec h'
  obtain ⟨_, _, _, hz⟩ := exists_liesOver_of_mem_productWithLine F.embedding F.gradingElement Y hR₀
  exact hz.imp (fun hm => hdom.1 hm) (fun hm => hdom.1 hm)

theorem one_mem_exceptionalIdeal_of_mul_eq_one {R' : Subalgebra k L} {x y : L} (hy : y ∈ R') (hx : x ∈ ({F.gradingElement} ∪
    {h | ∃ R ∈ Y, LiesOver F.embedding R' R ∧ ∃ g ∈ I R, h = F.embedding g / F.gradingElement})) (e : y * x = 1) :
    (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R' := by
  refine (mem_exceptionalIdeal F I).2 ⟨R'.one_mem, ?_⟩
  rw [← e]
  have hx' : x ∈ Submodule.span R' ({F.gradingElement} ∪
      {h | ∃ R ∈ Y, LiesOver F.embedding R' R ∧ ∃ g ∈ I R, h = F.embedding g / F.gradingElement}) :=
    Submodule.subset_span hx
  exact Submodule.smul_mem _ (⟨y, hy⟩ : R') hx'

theorem one_mem_exceptionalIdeal_iff (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R' : Subalgebra k L} (h : R' ∈ blowupOfProduct F.embedding F.gradingElement Y I) :
    (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R' ↔ MemLocalRings F.embedding F.gradingElement Y I R' := by
  obtain ⟨hloc, RY, hRY, hoY, hcase⟩ := mem_cobordismBlowup_cases F I hY h
  have hz0 : F.gradingElement ≠ 0 := parameter_ne_zero F
  constructor
  · intro h1
    rcases hcase with hinv | ⟨hz, hall⟩ | ⟨t, ht, ht0, hzt, hall⟩
    · exact Or.inl hinv
    · by_contra hM
      have hsub : ({F.gradingElement} ∪
          {h | ∃ R ∈ Y, LiesOver F.embedding R' R ∧ ∃ g ∈ I R, h = F.embedding g / F.gradingElement}) ⊆
          _root_.Desingularization.LogRegularModels.nonUnits R' := by
        rintro s (hs | ⟨R, hR, hRo, g, hg, rfl⟩)
        · rw [Set.mem_singleton_iff] at hs
          subst hs
          exact ⟨hz, fun hu => hM (Or.inl hu.2.2)⟩
        · have hReq : R = RY := eq_of_over_of_over F.embedding hY hloc hR hRY hRo hoY
          have hgY : g ∈ I RY := hReq ▸ hg
          refine ⟨hall g hgY, fun hu => hM (Or.inr ⟨R, hR, hRo, g, hg, ?_, ?_, ?_⟩)⟩
          · rintro rfl
            exact hu.2.1 (by simp)
          · have hinv := hu.2.2
            rwa [inv_div] at hinv
          · intro f hf
            have hig : F.embedding g ≠ 0 := by
              intro h0
              exact hu.2.1 (by rw [h0, zero_div])
            have hzg : F.gradingElement / F.embedding g ∈ R' := by
              have hinv := hu.2.2
              rwa [inv_div] at hinv
            have hsplit : F.embedding f / F.embedding g =
                (F.embedding f / F.gradingElement) * (F.gradingElement / F.embedding g) := by
              field_simp
            rw [hsplit]
            exact mul_mem (hall f (hReq ▸ hf)) hzg
      have h1' := ((mem_exceptionalIdeal F I).1 h1).2
      have hnon : (1 : L) ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
        rw [← Localizations.spanIn_nonUnits_eq hloc]
        exact spanIn_mono hsub h1'
      exact NormalizedBlowupProperties.one_not_mem_nonUnits hnon
    · exact Or.inr ⟨RY, hRY, hoY, t, ht, ht0, hzt, hall⟩
  · rintro (hinv | ⟨R, hR, hRo, g, hg, hg0, hzg, _⟩)
    · exact one_mem_exceptionalIdeal_of_mul_eq_one F I hinv
        (Set.mem_union_left _ (Set.mem_singleton _)) (inv_mul_cancel₀ hz0)
    · have hig : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg0
      refine one_mem_exceptionalIdeal_of_mul_eq_one F I hzg
        (Set.mem_union_right _ ⟨R, hR, hRo, g, hg, rfl⟩) ?_
      rw [div_mul_div_comm, mul_comm F.gradingElement, div_self (mul_ne_zero hig hz0)]

theorem inCobordismOpen_of_dominates (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R₂ R' : Subalgebra k L} (h₂ : R₂ ∈ blowupOfProduct F.embedding F.gradingElement Y I) (hl' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₂) (hO : MemLocalRings F.embedding F.gradingElement Y I R') : MemLocalRings F.embedding F.gradingElement Y I R₂ := by
  obtain ⟨_, RY, hRY, hoY, hcase⟩ := mem_cobordismBlowup_cases F I hY h₂
  have hz0 : F.gradingElement ≠ 0 := parameter_ne_zero F
  have key : ∀ x ∈ R₂, x ≠ 0 → x⁻¹ ∈ R' → x⁻¹ ∈ R₂ := by
    intro x hx hx0 hxi
    by_contra hni
    have hn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R₂ := ⟨hx, fun hu => hni hu.2.2⟩
    exact (hd.2 hn).2 ⟨hd.1 hx, hx0, hxi⟩
  rcases hcase with hinv | ⟨hz, hall⟩ | ⟨t, ht, ht0, hzt, hall⟩
  · exact Or.inl hinv
  · rcases hO with hinv | ⟨R, hR, hRo, g, hg, hg0, hzg, _⟩
    · exact Or.inl (key _ hz hz0 hinv)
    · have hRo₂ : LiesOver F.embedding R' RY := liesOver_of_dominates F.embedding hd hoY
      have hReq : R = RY := eq_of_over_of_over F.embedding hY hl' hR hRY hRo hRo₂
      have hgY : g ∈ I RY := hReq ▸ hg
      have hig : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg0
      have hzg₂ : F.gradingElement / F.embedding g ∈ R₂ := by
        have hm := key _ (hall g hgY) (div_ne_zero hig hz0) (by rwa [inv_div])
        rwa [inv_div] at hm
      refine Or.inr ⟨RY, hRY, hoY, g, hgY, hg0, hzg₂, fun f hf => ?_⟩
      have hsplit : F.embedding f / F.embedding g =
          (F.embedding f / F.gradingElement) * (F.gradingElement / F.embedding g) := by
        field_simp
      rw [hsplit]
      exact mul_mem (hall f hf) hzg₂
  · exact Or.inr ⟨RY, hRY, hoY, t, ht, ht0, hzt, hall⟩

end
end Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
