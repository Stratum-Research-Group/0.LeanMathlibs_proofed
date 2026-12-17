import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupPrincipalization
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealModification
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealPrincipal
noncomputable section

namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open scoped Pointwise

universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isPrincipalAt_pullback_iff_isOver_normalizedBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {W W' : ModelSpace vk K} {I : IdealSheaf vk K}
    (hW : IsSeparatedVariety W) (hIi : IsCoherentIdealSheaf W I) (hP : ∀ R ∈ W', IsPoint R) (hO : IsOver W' W) :
    (∀ R ∈ W', IsPrincipalAt (pullback W I) R) ↔ IsOver W' (normalizedBlowup W I) := by
  have hv := hN.var hW hIi
  constructor
  · intro h R' hR'
    obtain ⟨R0, hR0, d0⟩ := hO R' hR'
    have pt := hB.pt (hP R' hR')
    obtain ⟨g, hg⟩ := h R' hR'
    rw [hI.pull_at hW hR0 pt.1 d0] at hg
    exact hN.up hW hIi hR0 pt.1 pt.2.1 d0 ⟨g, hg⟩
  · intro h R' hR'
    obtain ⟨R'', hR'', d⟩ := h R' hR'
    exact isPrincipalAt_pullback_of_dominates hB hV hI hW hv.1 hv.2.1.1 hR'' (hB.pt (hP R' hR')).1 d (hv.2.2.1 R'' hR'')

theorem normalizedBlowup_eq_of_isPrincipalAt_pullback (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {W : ModelSpace vk K} {I J : IdealSheaf vk K}
    (hW : IsSeparatedVariety W) (hIi : IsCoherentIdealSheaf W I) (hJi : IsCoherentIdealSheaf W J) (h1 : ∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R)
    (h2 : ∀ R ∈ normalizedBlowup W I, IsPrincipalAt (pullback W J) R) : normalizedBlowup W I = normalizedBlowup W J := by
  have vI := hN.var hW hIi
  have vJ := hN.var hW hJi
  apply hV.eq_of_over vI.1 vJ.1
  · exact (isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN hW hJi (fun R hR => isPoint_of_isSeparatedVariety hV vI.1 hR) vI.2.1.1).1 h2
  · exact (isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isPoint_of_isSeparatedVariety hV vJ.1 hR) vJ.2.1.1).1 h1

theorem normalizedBlowup_idealMul (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {W : ModelSpace vk K} {I J : IdealSheaf vk K}
    (hW : IsSeparatedVariety W) (hIi : IsCoherentIdealSheaf W I) (hJi : IsCoherentIdealSheaf W J) :
    normalizedBlowup W (idealMul I J) = normalizedBlowup (normalizedBlowup W I) (pullback W J) := by
  have vM := hN.var hW hIi
  have hJM : IsCoherentIdealSheaf (normalizedBlowup W I) (pullback W J) := (hI.pull_idl hW (isOpenSubspace_self_of_isSeparatedVariety hV vM.1) vM.2.1.1 hJi).1
  have vV := hN.var vM.1 hJM
  have hMulCoherent : IsCoherentIdealSheaf W (idealMul I J) := (hI.ops hIi hJi).1
  have vN := hN.var hW hMulCoherent
  have oVW : IsOver (normalizedBlowup (normalizedBlowup W I) (pullback W J)) W := over_trans vV.2.1.1 vM.2.1.1
  apply hV.eq_of_over vN.1 vV.1
  · have pIJ : ∀ R ∈ normalizedBlowup W (idealMul I J), IsPrincipalAt (pullback W I) R ∧ IsPrincipalAt (pullback W J) R := by
      intro R hR
      obtain ⟨R0, hR0, d0⟩ := vN.2.1.1 R hR
      have hL := isLocalSubalgebra_of_isSeparatedVariety hB hV vN.1 hR
      obtain ⟨g, hg⟩ := vN.2.2.1 R hR
      have g0 := ne_zero_of_apply_eq_span_singleton hV hI vN.1 (hI.pull_idl hW (isOpenSubspace_self_of_isSeparatedVariety hV vN.1) vN.2.1.1 hMulCoherent).1 hR hg
      rw [(hI.pull_ops hW hL ⟨R0, hR0, d0⟩).1] at hg
      obtain ⟨a, ha⟩ := exists_span_eq_singleton_of_idealMul_eq hB hL g0 hg
      rw [idealMul_comm] at hg
      obtain ⟨b, hb⟩ := exists_span_eq_singleton_of_idealMul_eq hB hL g0 hg
      exact ⟨isPrincipalAt_of_span_eq_span_singleton rfl ha, isPrincipalAt_of_span_eq_span_singleton rfl hb⟩
    have oNM := (isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isPoint_of_isSeparatedVariety hV vN.1 hR) vN.2.1.1).1
      (fun R hR => (pIJ R hR).1)
    refine (isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN vM.1 hJM (fun R hR => isPoint_of_isSeparatedVariety hV vN.1 hR) oNM).1 fun R hR => ?_
    rw [isPrincipalAt_congr (hI.pull_pull hW vM.1 vM.2.1.1 (isLocalSubalgebra_of_isSeparatedVariety hB hV vN.1 hR) (oNM R hR))]
    exact (pIJ R hR).2
  · refine (isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN hW hMulCoherent (fun R hR => isPoint_of_isSeparatedVariety hV vV.1 hR) oVW).1 fun R hR => ?_
    obtain ⟨R0, hR0, d0⟩ := oVW R hR
    have hL := isLocalSubalgebra_of_isSeparatedVariety hB hV vV.1 hR
    rw [isPrincipalAt_congr (hI.pull_ops hW hL ⟨R0, hR0, d0⟩).1]
    refine principal_idealMul ((isPrincipalAt_pullback_iff_isOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isPoint_of_isSeparatedVariety hV vV.1 hR) oVW).2 vV.2.1.1 R hR) ?_
    have := vV.2.2.1 R hR
    rwa [isPrincipalAt_congr (hI.pull_pull hW vM.1 vM.2.1.1 hL (vV.2.1.1 R hR))] at this

theorem normalizedBlowup_idealPow (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {W : ModelSpace vk K} {I : IdealSheaf vk K} {n : ℕ}
    (hW : IsSeparatedVariety W) (hIi : IsCoherentIdealSheaf W I) (hn : 0 < n) : normalizedBlowup W (idealPow I n) = normalizedBlowup W I := by
  have hP : IsCoherentIdealSheaf W (idealPow I n) := (hI.ops hIi hIi).2.2.1 n
  have vP := hN.var hW hP
  have vI := hN.var hW hIi
  apply normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hP hIi
  · intro R hR
    obtain ⟨R0, hR0, d0⟩ := vI.2.1.1 R hR
    rw [isPrincipalAt_congr ((hI.pull_ops (J := I) hW (isLocalSubalgebra_of_isSeparatedVariety hB hV vI.1 hR) ⟨R0, hR0, d0⟩).2.2 n)]
    exact principal_idealPow (vI.2.2.1 R hR) n
  · intro R hR
    obtain ⟨R0, hR0, d0⟩ := vP.2.1.1 R hR
    have hL := isLocalSubalgebra_of_isSeparatedVariety hB hV vP.1 hR
    obtain ⟨g, hg⟩ := vP.2.2.1 R hR
    have g0 := ne_zero_of_apply_eq_span_singleton hV hI vP.1 (hI.pull_idl hW (isOpenSubspace_self_of_isSeparatedVariety hV vP.1) vP.2.1.1 hP).1 hR hg
    rw [(hI.pull_ops (J := I) hW hL ⟨R0, hR0, d0⟩).2.2 n] at hg
    obtain ⟨a, ha⟩ := exists_span_eq_singleton_of_idealPow_eq hB hL g0 hn hg
    exact isPrincipalAt_of_span_eq_span_singleton rfl ha

theorem isPrincipalAt_pullback_of_integralClosureIdeal_eq (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {W : ModelSpace vk K}
    {I J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJi : IsCoherentIdealSheaf W J)
    (h : ∀ R ∈ W, GlobalPrincipalization.integralClosureIdeal R (I R) = GlobalPrincipalization.integralClosureIdeal R (J R)) : ∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R := by
  intro R hR
  have vJ := hN.var hW hJi
  obtain ⟨R0, hR0, d⟩ := vJ.2.1.1 R hR
  have hL := isLocalSubalgebra_of_isSeparatedVariety hB hV vJ.1 hR
  have hn := normal_of_isSeparatedVariety hB hV vJ.1 hR
  obtain ⟨g, hg⟩ := vJ.2.2.1 R hR
  rw [hI.pull_at hW hR0 hL d] at hg
  refine ⟨g, ?_⟩
  rw [hI.pull_at hW hR0 hL d]
  have e1 : GlobalPrincipalization.integralClosureIdeal R (J R0) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g} := by
    rw [← (hC.span (R := R) (I := J R0)).2.1, hg, (hC.span (R := R) (I := {g})).2.1, hC.princ hn]
  have hJI : J R0 ⊆ GlobalPrincipalization.integralClosureIdeal R (I R0) := by
    intro y hy
    have := subset_integralClosureIdeal hC (R := R0) hy
    rw [← h R0 hR0] at this
    exact hC.mono d.1 (subset_integralClosureIdeal hC) this
  apply span_eq_span_singleton_of_mem_integralClosureIdeal hB hC hL
  · intro x hx
    have := subset_integralClosureIdeal hC (R := R0) hx
    rw [h R0 hR0] at this
    rw [← e1]
    exact hC.mono d.1 (subset_integralClosureIdeal hC) this
  · have hgs : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R0) := by rw [hg]; exact subset_span rfl
    exact hC.mono le_rfl hJI ((hC.span (R := R) (I := J R0)).2.2.1 hgs)

theorem normalizedBlowup_eq_of_integralClosureIdeal_eq (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {W : ModelSpace vk K}
    {I J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hIi : IsCoherentIdealSheaf W I) (hJi : IsCoherentIdealSheaf W J)
    (h : ∀ R ∈ W, GlobalPrincipalization.integralClosureIdeal R (I R) = GlobalPrincipalization.integralClosureIdeal R (J R)) : normalizedBlowup W I = normalizedBlowup W J :=
  normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi (isPrincipalAt_pullback_of_integralClosureIdeal_eq hB hV hI hC hN hW hJi h)
    (isPrincipalAt_pullback_of_integralClosureIdeal_eq hB hV hI hC hN hW hIi fun R hR => (h R hR).symm)

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal
