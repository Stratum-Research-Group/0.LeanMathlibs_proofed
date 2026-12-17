import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TubeCenters
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) {J : IdealSheaf vk K}
    (hJ : F.IsAdmissibleIdeal F.X J) : IsSeparatedVariety (normalizedBlowup F.X J) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup F.X J) ∧ IsModification (normalizedBlowup F.X J) F.X ∧
      F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X F.π) ∧ F.tube (normalizedBlowup F.X J) = F.tube F.X ∧
      ∀ R, (R ∈ normalizedBlowup F.X J ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R) := by
  obtain ⟨v1, v2, -, v4, v5⟩ := hN2.isVariety j F F.X J F.var F.inv hJ.1 hJ.2.1
  have md := (hN.var F.var hJ.1).2.1
  have pq := hI.pull_idl (W := F.X) (W' := normalizedBlowup F.X J) (J := F.π) F.var (isOpenSubspace_self_of_isSeparatedVariety v1) md.1 F.idl
  refine ⟨v1, v2, md, ⟨pq.1, pq.2.2 F.G F.inv v2 F.πinv, isCosupportedIn_self (isOpenSubspace_self_of_isSeparatedVariety v1) pq.1⟩, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨h1, h2, R, hR, c⟩
      obtain ⟨R0, h0, d⟩ := md.1 R hR
      exact ⟨h1, h2, R0, h0, hasCenter_of_dominates c d⟩
    · rintro ⟨h1, h2, R, hR, c⟩
      obtain ⟨R', ⟨a, b⟩, -⟩ := v5 w ⟨R, hR, c⟩ ⟨w.R, h1, rfl, one_mem_of_one_mem_boundaryIdeal hJ h1 h2⟩
      exact ⟨h1, h2, R', a, b⟩
  · intro R; constructor
    · rintro ⟨hR, h1⟩
      obtain ⟨R0, h0, d⟩ := md.1 R hR
      have hl := isLocalSubalgebra_of_isSeparatedVariety hB v1 hR
      rw [hI.pull_at (J := F.π) F.var h0 hl d] at h1
      have o : (1 : K) ∈ F.π R0 := by
        by_contra hn
        have s : F.π R0 ⊆ nonunitsIn R := fun f hf => d.2 ⟨apply_subset (isOpenSubspace_self_of_isSeparatedVariety F.var) F.idl h0 hf,
          fun u => hn (one_mem_of_isUnitIn_mem (span_apply_eq (isOpenSubspace_self_of_isSeparatedVariety F.var) F.idl h0) hf u)⟩
        have h3 : (1 : K) ∈ nonunitsIn R := by rw [← hB.nonU_add hl]; exact span_mono s h1
        exact h3.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
      have e : R = R0 := hV.dom_eq v1 hR (v4 R0 h0 (one_mem_of_one_mem_boundaryIdeal hJ h0 o)) hl (dominates_refl R) d
      rw [e]; exact ⟨h0, o⟩
    · rintro ⟨hR, h1⟩
      exact ⟨v4 R hR (one_mem_of_one_mem_boundaryIdeal hJ hR h1), one_mem_pullback_of_one_mem_boundaryIdeal hR h1⟩

theorem isAdmissibleBlowup_self_and_isAdmissibleIdeal_boundary (hI : IdealSheafProperties vk) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) (F : EquivariantVarietyWithBoundary vk K j) : F.IsAdmissibleBlowup F.X ∧ F.IsAdmissibleIdeal F.X F.π :=
  ⟨frameSpaceIsModel_of_normalizedBlowupIsVariety hN2.isVariety j F, F.idl, F.πinv, fun R hR => by
    rw [hI.pull_self F.var F.idl hR]; exact isCosupportedIn_self (isOpenSubspace_self_of_isSeparatedVariety F.var) F.idl R hR⟩

theorem existsUnique_mem_hasCenter_of_mem_tube (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) (hPt : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K)
    {W : ModelSpace vk K} {w : SeminormPoint vk K} (hW : F.IsAdmissibleBlowup W) (hw : w ∈ F.tube F.X) : ∃! R, R ∈ W ∧ w.HasCenter R := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨v1, -, -, -, te, -⟩ := normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  rw [← te] at hw
  obtain ⟨-, -, R, hR, c⟩ := hw
  exact ⟨R, ⟨hR, c⟩, fun R' ⟨h', c'⟩ => hPt.cen_uniq v1 h' hR c' c⟩

theorem exists_mem_tube_hasCenter_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) (hPt : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K)
    (hVT : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.ValuativeCriteria vk K) {W : ModelSpace vk K} {R} (hW : F.IsAdmissibleBlowup W) (hR : R ∈ W) :
    (∃ w ∈ F.tube F.X, w.R = ⊤ ∧ w.HasCenter R) ∧ ((1 : K) ∉ pullback F.X F.π R → ∃ w ∈ F.normalizedTube, w.R = ⊤ ∧ w.HasCenter R) := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨v1, -, md, -⟩ := normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  obtain ⟨w, wt, c⟩ := hVT.ex (isPoint_of_isSeparatedVariety v1 hR)
  obtain ⟨R0, h0, d⟩ := md.1 R hR
  have c0 := hasCenter_of_dominates c d
  have top1 : (1 : K) ∈ F.π w.R := by rw [wt]; exact one_mem_apply_top hV F.var F.idl
  have tX : w ∈ F.tube F.X := ⟨by rw [wt]; exact hV.top F.var, top1, R0, h0, c0⟩
  refine ⟨⟨w, tX, wt, c⟩, fun hn => ?_⟩
  have hϖ1 : vk F.ϖ ≤ 1 := by
    have h := F.nrm
    have : ((vk F.ϖ : NNReal) : ℝ) ≤ 1 := by rw [h]; exact Real.exp_le_one_iff.2 (by norm_num)
    exact_mod_cast this
  have hϖ0 : F.ϖ ≠ 0 := by
    intro h0
    have h := F.nrm
    rw [h0, map_zero, NNReal.coe_zero] at h
    exact (Real.exp_pos (-1)).ne' h.symm
  have hϖR0 : algebraMap k K F.ϖ ∈ R0 := R0.algebraMap_mem (⟨F.ϖ, hϖ1⟩ : vk.integer)
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := hPt.norm (J := F.π) F.var h0 c0 (Set.finite_singleton (algebraMap k K F.ϖ))
    ⟨_, rfl⟩ (Set.singleton_subset_iff.2 hϖR0) (F.const R0 h0)
  rw [Set.mem_singleton_iff.1 hgT] at hg
  have lt1 : idealNorm F.X F.π w < 1 := by
    rw [hg]
    have gπ : algebraMap k K F.ϖ ∈ F.π R0 := by rw [F.const R0 h0]; exact subset_span rfl
    refine (c0.2 _ hϖR0).2.2 fun u => hn ?_
    exact subset_span ⟨R0, h0, d, one_mem_of_isUnitIn_mem (span_apply_eq (isOpenSubspace_self_of_isSeparatedVariety F.var) F.idl h0) gπ u⟩
  have hL : idealNorm F.X F.π w = Real.exp (-1) := by
    rcases w.triv with h | h
    · rw [hg, h, F.nrm]
    · rw [hg, h _ hϖ0] at lt1; exact absurd lt1 (lt_irrefl 1)
  exact ⟨w, ⟨tX, hL⟩, wt, c⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup
