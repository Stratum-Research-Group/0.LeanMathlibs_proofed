import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFunctionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def IsSncOfIsSemistableLevelForm {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W → Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L W →
    ∀ R ∈ W, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer (L.comapSubalgebra R) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem algebraMap_carrier_mem_of_valuation_le_one (R : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ R :=
  R.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem span_algebraMap_subset_of_valuation_le (R : Subalgebra g.vE.integer K) {a b : g.Eb} (hb : b ≠ 0) (h : g.vE a ≤ g.vE b) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K a} ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K b} := by
  have hc : g.vE (a / b) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ h zero_le
  refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
  intro x hx
  rw [Set.mem_singleton_iff.1 hx]
  refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap g.Eb K (a / b), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_carrier_mem_of_valuation_le_one R hc⟩, ?_⟩
  show algebraMap g.Eb K (a / b) * algebraMap g.Eb K b = algebraMap g.Eb K a
  rw [← map_mul, div_mul_cancel₀ _ hb]

theorem pullback_boundaryIdeal_eq_uniformizerIdeal {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R' : Subalgebra g.vE.integer K} (h : ∃ R ∈ F.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R' = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R' := by
  have heq : g.vE F.ϖ = g.vE g.π := NNReal.coe_injective (F.nrm.trans g.nrm.symm)
  have hϖ : F.ϖ ≠ 0 := by
    intro h0
    have h1 : g.vE g.π = 0 := by rw [← heq, h0, map_zero]
    exact g.π_ne ((g.vE.zero_iff).1 h1)
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {algebraMap g.Eb K F.ϖ} := by
    apply Set.Subset.antisymm
    · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
      rintro f ⟨R, hR, hd, hf⟩
      rw [F.const R hR] at hf
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
      exact Submodule.mem_span_singleton.2 ⟨⟨a, hd.1 a.2⟩, rfl⟩
    · obtain ⟨R, hR, hd⟩ := h
      refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      refine Submodule.subset_span ⟨R, hR, hd, ?_⟩
      rw [F.const R hR]; exact Submodule.subset_span rfl
  rw [h1]
  exact Set.Subset.antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_algebraMap_subset_of_valuation_le R' g.π_ne heq.le) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_algebraMap_subset_of_valuation_le R' hϖ heq.ge)

theorem numVertices_eq_zero_of_not_isVertical {πR : Set K} {R : Subalgebra g.vE.integer K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hh : ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : C.m = 0 := by
  by_contra hm
  apply hh
  show algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R
  rw [C.maxl]
  refine Submodule.subset_span (Or.inl ⟨(g.π, 0), ?_, g.π_ne, ?_, ?_⟩)
  · intro s
    show g.vE (g.π * ((∏ i, C.t s i ^ (0 : Fin C.r → ℤ) i : g.Ebˣ) : g.Eb)) ≤ 1
    simpa using g.π_lt.le
  · intro h
    have h2 : g.vE (g.π⁻¹ * ((∏ i, C.t ⟨0, Nat.pos_of_ne_zero hm⟩ i ^ (-(0 : Fin C.r → ℤ)) i : g.Ebˣ) : g.Eb)) ≤ 1 :=
      h ⟨0, Nat.pos_of_ne_zero hm⟩
    have h3 : (g.vE g.π)⁻¹ ≤ 1 := by simpa using h2
    have hpos : 0 < g.vE g.π := zero_lt_iff.2 ((g.vE.ne_zero_iff).2 g.π_ne)
    exact absurd g.π_lt (not_lt.2 ((inv_le_one₀ hpos).1 h3))
  · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
end

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization in
theorem semistableRefinementExists_of_existsSemistableRefinement {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE)
    (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hNb : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE) (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hUp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsSncOfIsSemistableLevelForm g) (hS : Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SemistableRefinementExists g.vE := by
  intro K _ _ j F W V hmW hVo hgood
  obtain ⟨hWv, -, hmod, -, -, -⟩ := hM.var hmW
  have hdomW : ∀ R ∈ W, ∃ R₀ ∈ F.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀ := hmod.1
  by_cases hne : V.Nonempty
  swap
  · refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V (fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {1}), ⟨_, ?_, ?_, rfl⟩, ?_⟩
    · intro A _ _
      exact ⟨{1}, Set.finite_singleton _, fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact A.one_mem,
        ⟨1, rfl, one_ne_zero⟩, fun _ _ => rfl⟩
    · intro R hR; exact (hne ⟨R, hR⟩).elim
    · rintro R' ⟨R, hR, -⟩; exact (hne ⟨R, hR⟩).elim
  have hVv : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V := hV.openVar _ V _ hWv hVo hne
  have hVoo : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπV : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R := fun R hR => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pullback_boundaryIdeal_eq_uniformizerIdeal F (hdomW R (hVo.1 hR))
  have hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isFunctionField_of_isSeparatedVariety g hVv
  obtain ⟨L₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_level_of_isFunctionField g hF
  obtain ⟨_, L, 𝔨, _, _, hk, hmono, _, hl, hss⟩ := hS 1 (fun _ => K) (fun _ => V) (fun _ => hF) (fun _ => hVv)
    (fun _ R hR => by
      have h := hgood R hR
      show Nonempty (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R))
      rw [← hπV R hR]; exact h) (fun _ => L₁)
  obtain ⟨hkidl, hkcos, hkvar⟩ := hk 0
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V (𝔨 0), ⟨𝔨 0, hkidl, fun R hR => ?_, rfl⟩, fun R' hR' => ?_⟩
  · have h := hmono 0 R hR
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials at h ⊢
    rw [hπV R hR]; exact h
  · obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id hR'
    by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R'
    · obtain ⟨R₀, hR₀, hd₀⟩ := hdomW R (hVo.1 hR)
      have hπ' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R' = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pullback_boundaryIdeal_eq_uniformizerIdeal F ⟨R₀, hR₀, hd₀.1.trans hd.1, hd₀.2.trans hd.2⟩
      have h := hUp K _ (L 0) hkvar (hl 0).2.2 R' hR' hv (hss 0 R' hR' hv).1 (hss 0 R' hR' hv).2
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt at h ⊢
      rw [hπ']; exact h
    · have hπR : algebraMap g.Eb K g.π ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_carrier_mem_of_valuation_le_one R g.π_lt.le
      have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
        by_contra hU
        exact hv (hd.2 ⟨hπR, hU⟩)
      have h1π : (1 : K) ∈ Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R :=
        Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, inv_mul_cancel₀ hU.2.1⟩
      obtain ⟨-, n, hn⟩ := hkcos R hR h1π
      obtain ⟨hsub, hspan, -⟩ := hI.at_pt hVoo hkidl hR
      rw [one_pow] at hn
      have hpr : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (𝔨 0) R := by
        refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
        · intro x hx
          exact Submodule.mem_span_singleton.2 ⟨⟨x, hsub hx⟩, mul_one x⟩
        · rw [← hspan]
          refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
          intro x hx
          rw [Set.mem_singleton_iff.1 hx]; exact hn
      have hRn : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V (𝔨 0) := (hNb.of_princ hVv hkidl hR).2 hpr
      obtain ⟨A, hA, hRA, -⟩ := hV.pt hkvar hR'
      have hloc := (hB.pt ⟨A, hA, hRA⟩).1
      have hRR : R = R' := hV.dom_eq hkvar hRn hR' hloc hd ⟨le_rfl, subset_rfl⟩
      subst hRR
      obtain ⟨C⟩ := hgood R hR
      exact ⟨C, Or.inl (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.numVertices_eq_zero_of_not_isVertical C hv)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
