import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CoherenceOfExtendedIdeals
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealFiniteGeneration
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranscendentalAdjunction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem essFiniteType_of_adjoin_eq (A : Subalgebra g.vE.integer K) (t : Finset K) (ht : Algebra.adjoin g.vE.integer (t : Set K) = A)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : Algebra.EssFiniteType g.Eb K := by
  have hle : ∀ x ∈ A, x ∈ Algebra.adjoin g.Eb (t : Set K) := by
    intro x hx
    rw [← ht] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r => exact (Algebra.adjoin g.Eb (t : Set K)).algebraMap_mem (r : g.Eb)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨t, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  refine ⟨b, hle b hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
  rw [div_mul_cancel₀ a hb0]
  exact hle a ha

theorem isChartDefinedOver_of_adjoin_eq (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (t : Finset K)
    (ht : Algebra.adjoin g.vE.integer (t : Set K) = A) (h : ∀ x ∈ t, ∃ y : L.formField, L.incl y = x) : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := by
  classical
  have hsub : (t : Set K) ⊆ L.incl '' Set.univ := by
    intro z hz
    obtain ⟨y, hy⟩ := h z hz
    exact ⟨y, trivial, hy⟩
  obtain ⟨s', -, hs'⟩ := Finset.subset_set_image_iff.mp hsub
  have h1 := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L s').1
  rw [← Finset.coe_image, hs', ht] at h1
  exact h1

theorem exists_finite_span_eq_span_extendFrom (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V J)
    {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) :
    ∃ T' : Set K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A) := by
  classical
  obtain ⟨s, hs, hsB, hcov⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.exists_finite_affineChart_cover hB hVr hV hA
  choose! S hSf hSB hS0 hSJ using fun B (hBs : B ∈ s) => hJ B (hsB B hBs).1 (hsB B hBs).2.2
  choose! tB htB using fun B (hBs : B ∈ s) => (hsB B hBs).1.1
  obtain ⟨tA, htA⟩ := hA.1
  have hcu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A = (A : Set K) ∩ ⋂ B ∈ hs.toFinset, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (S B) := by
    ext f
    constructor
    · rintro ⟨hfA, hf⟩
      refine ⟨hfA, Set.mem_iInter₂.2 fun B hBu => ?_⟩
      have hBs := hs.mem_toFinset.1 hBu
      refine hB.span_local.2 fun R hR => ?_
      rw [← hSJ B hBs R hR]
      exact hf R ((hsB B hBs).2.2 hR) ((hsB B hBs).2.1.trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.le_of_mem_spec hR))
    · rintro ⟨hfA, hf⟩
      refine ⟨hfA, fun R' hR' hle => ?_⟩
      obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
      rw [hSJ B hBs R' hR'B]
      exact hB.span_local.1 (Set.mem_iInter₂.1 hf B (hs.mem_toFinset.2 hBs)) R' hR'B
  obtain ⟨L₁⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.essFiniteType_of_adjoin_eq A tA htA hA.2.1)
  let F : Set K := (tA : Set K) ∪ ⋃ B ∈ s, ((tB B : Set K) ∪ S B)
  have hF : F.Finite := tA.finite_toSet.union (hs.biUnion fun B hBs => (tB B).finite_toSet.union (hSf B hBs))
  obtain ⟨L, -, hLF⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ hF.toFinset
  have hin : ∀ x ∈ F, ∃ y : L.formField, L.incl y = x := fun x hx => hLF x (hF.mem_toFinset.2 hx)
  have hAL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.isChartDefinedOver_of_adjoin_eq L A tA htA fun x hx => hin x (Or.inl hx)
  have hBL : ∀ B ∈ s, Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L B := fun B hBs =>
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.isChartDefinedOver_of_adjoin_eq L B (tB B) (htB B hBs) fun x hx => hin x (Or.inr (Set.mem_biUnion hBs (Or.inl hx)))
  have hSL : ∀ B ∈ s, Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver L B (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (S B)) := by
    intro B hBs
    have e : L.incl '' (L.incl ⁻¹' S B) = S B := Set.image_preimage_eq_of_subset fun x hx => by
      obtain ⟨y, hy⟩ := hin x (Or.inr (Set.mem_biUnion hBs (Or.inr hx)))
      exact ⟨y, hy⟩
    have e2 : L.spanImage B (L.incl ⁻¹' S B) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (S B) := by rw [Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.spanImage, e]
    rw [← e2]
    exact Desingularization.SemistableReduction.LevelSubrings.isIdealDefinedOver_spanImage L B _
  have hI : ∀ u : Finset (Subalgebra g.vE.integer K), (∀ B ∈ u, B ∈ s) →
      Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver L A ((A : Set K) ∩ ⋂ B ∈ u, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (S B)) := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simpa using Desingularization.SemistableReduction.LevelSubrings.isIdealDefinedOver_self L A
    | insert b u _ ih =>
      intro hu
      have hb := hu b (Finset.mem_insert_self b u)
      have e : (A : Set K) ∩ ⋂ B ∈ insert b u, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (S B) =
          (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span b (S b) ∩ A) ∩ ((A : Set K) ∩ ⋂ B ∈ u, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (S B)) := by
        rw [Finset.set_biInter_insert]; ext x; simp only [Set.mem_inter_iff]; tauto
      rw [e]
      exact Desingularization.SemistableReduction.LevelSubrings.isIdealDefinedOver_inter_of_isChartDefinedOver Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm hAL
        (Desingularization.SemistableReduction.LevelSubrings.isIdealDefinedOver_inter_subalgebra_of_le Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm hAL (hBL b hb) (hsB b hb).2.1 (hSL b hb))
        (ih fun B hB => hu B (Finset.mem_insert_of_mem hB))
  obtain ⟨T, hTf, -, hTeq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finite_span_eq_of_isIdealDefinedOver L A ⟨tA, htA⟩ hAL _ Set.inter_subset_left
    (hI hs.toFinset fun B hB => hs.mem_toFinset.1 hB)
  refine ⟨T, hTf, ?_⟩
  rw [hcu, hTeq, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.span_idem]

theorem isCoherentIdealSheaf_extendFrom (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V)
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V J) (W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.isCoherentIdealSheaf_extendFrom_of_fg hB hVr hV hJ W fun _ hA _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.exists_finite_span_eq_span_extendFrom hB hVr hV hJ hA

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
