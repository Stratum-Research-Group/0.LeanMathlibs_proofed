import Foliation.AllRanks.Local.TerminalCase.TerminalChartInputs
import Foliation.AllRanks.Local.TerminalCase.IntegralityBeforeThickData
import Foliation.AllRanks.Local.Splitting.AdjointBracketMatrix
import Foliation.AllRanks.Local.TerminalCase.ChartTransportAndRules

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule GoodLocus Statement TerminalCase Splitting Curves.LocalToGlobal Foliation.Statement TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem connMatrixAt_mem_of_forall_mem {A : AlgebroidData k Ω} (M : AlgebroidModule A) (X : Fin A.ρ → Ω) (L : IntermediateField k Ω) (hX : ∀ k', X k' ∈ L)
    (hB : ∀ k' l l', M.connMatrix k' l l' ∈ L) (l l' : Fin M.rank) : M.connMatrixAt X l l' ∈ L := by
  unfold AlgebroidModule.connMatrixAt
  rw [Matrix.sum_apply]
  exact sum_mem fun k' _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_mem (hX k') (hB k' l l')

theorem terminalIntegralElementsMemIntegers : TerminalIntegralElementsMemIntegers (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS hDj j
  classical
  have hS := hTS.isStdG.toIsStandardRings
  have hstd : IsStandardFramedSetup S.residueField S.frame := hS.frame_standard
  have hF : S.frame.IsMonomialFrame := hstd.2
  have hφ := phi_scaledFrameAnchor_nonneg TS hTS j
  have hnorm : ∀ h, ‖TS.frame.scaledFrameAnchor S.frame j h‖ ≤ ‖h‖ := norm_derivation_apply_le_of_phi_nonneg _ hφ
  have hKKa : ∀ a ∈ S.residueField, a ∈ algClosureInCompletion S.residueField := fun a ha => Curves.Local.NormalModule.le_relAlgClosure S.residueField ha
  have hdKa : ∀ a ∈ algClosureInCompletion S.residueField, TS.frame.scaledFrameAnchor S.frame j a ∈ algClosureInCompletion S.residueField := fun a ha => by
    rw [← hDj j ⟨a, ha⟩]; exact (TS.residueFrameDeriv j ⟨a, ha⟩).2
  have hxKa : ∀ γ ∈ divisibleValueGroup S.residueField, S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := fun γ hγ =>
    CodimOne.CurvesInputs.towerTopField_le_Ka_of_std TS.denseBlockDataNoDeriv hTS.denseBlock_derivationFree (CodimOne.CurvesInputs.xpow_mem_towerTopField TS.denseBlockDataNoDeriv hTS.denseBlock_derivationFree hγ)
  have hhb : ∀ k', TS.frame.frameMatrix j k' ∈ S.residueField := fun k' => by
    obtain ⟨hO, hev, -⟩ := hTS.frameLift_ev j k'
    rw [← hev, hS.residueEval_eq_residueMap _ hO]; exact hS.residueMap_mem _ hO
  have hdM : ∀ k', TS.frame.scaledFrameMatrix S.frame j k' ∈ algClosureInCompletion S.residueField := fun k' => by
    show S.frame.valuePow (TS.frame.frameExponent j) * TS.frame.frameMatrix j k' ∈ _
    exact mul_mem (hxKa _ (hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup j)) (hKKa _ (hhb k'))
  have hab : ∀ k' i, TS.boundaryCoeff k' i ∈ S.residueField := fun k' i => by
    rw [← hTS.boundaryCoeff_eq_ev k' i]
    apply hS.residueEval_mem_residueField
    obtain ⟨-, hlam⟩ := (hTS.derivBasis_mem k').2
    unfold boundaryParam boundaryNat
    split_ifs with hi
    · obtain ⟨g, hg, hXg⟩ := hlam ⟨i, hi⟩ i.isLt
      rw [hXg]
      by_cases h0 : S.regularParams ⟨i, hi⟩ = 0
      · rw [h0, zero_mul, div_zero]; exact zero_mem _
      · rw [mul_div_cancel_left₀ _ h0]; exact hg
    · rw [map_zero, div_zero]; exact zero_mem _
  obtain ⟨hunit, hiff⟩ := hTS.isTerminalFrame.scaledFrameMatrix_isLatticeBasis
  have hrow : MemRowLattice (TS.frame.scaledFrameMatrix S.frame) (TS.frame.scaledFrameMatrix S.frame j) := by
    intro l
    have e : (Matrix.vecMul (TS.frame.scaledFrameMatrix S.frame j) (TS.frame.scaledFrameMatrix S.frame)⁻¹) l = (TS.frame.scaledFrameMatrix S.frame * (TS.frame.scaledFrameMatrix S.frame)⁻¹) j l := by
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [e, Matrix.mul_nonsing_inv _ hunit, Matrix.one_apply]
    split_ifs <;> simp
  have htau := (hiff _).2 hrow
  refine ⟨fun l => ?_, fun q => ?_, fun i => ?_, fun l l' => ?_⟩
  · have hx := hKKa _ (hF.valueCoord_mem l)
    refine ⟨div_mem (hdKa _ hx) hx, ?_⟩
    show ‖TS.frame.scaledFrameAnchor S.frame j (S.frame.valueCoord l) / S.frame.valueCoord l‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (hnorm _) (norm_nonneg _)
  · exact ⟨hdKa _ (hKKa _ (hF.residueCoord_mem q)), (hnorm _).trans (hF.norm_residueCoord_le_one q)⟩
  · refine ⟨sum_mem fun k' _ => mul_mem (hdM k') (hKKa _ (hab k' i)), ?_⟩
    have h1 : TS.toCoordData.tauSeminorm S.frame (TS.frame.scaledFrameMatrix S.frame j) ≤ addVal (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (iInf_le _ i))
    exact zero_le_nu_iff.mp (htau.trans h1)
  · refine ⟨?_, hTS.adaptedConnMatrix₂_integral j l l'⟩
    have hg := gauge_monomialDiagonal_apply hF (TS.frame.scaledFrameAnchor S.frame j) (TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j)) TS.adaptedExponent₂ hTS.adaptedExponent₂_mem_divisibleValueGroup l l'
    unfold TerminalSettingData.adaptedConnMatrix₂
    erw [hg]
    have hB2 : ∀ k' (a b : Fin (S.dim - S.numRoots)), TS.connMatrix₂ k' a b ∈ algClosureInCompletion S.residueField := by
      intro k' a b
      obtain ⟨bb, hb, -, hev⟩ := hTS.connection₂_spec k' a
      rw [← hev b]; exact hKKa _ (hS.residueEval_mem_residueField _ (hb b))
    have hB : TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) l l' ∈ algClosureInCompletion S.residueField := connMatrixAt_mem_of_forall_mem TS.toCoordData.module₂ _ _ hdM hB2 l l'
    refine add_mem (mul_mem (hxKa _ (sub_mem (hTS.adaptedExponent₂_mem_divisibleValueGroup l) (hTS.adaptedExponent₂_mem_divisibleValueGroup l'))) hB) ?_
    split_ifs
    · exact div_mem (hdKa _ (hxKa _ (hTS.adaptedExponent₂_mem_divisibleValueGroup l))) (hxKa _ (hTS.adaptedExponent₂_mem_divisibleValueGroup l))
    · exact zero_mem _

end Foliation.AllRanks.Local.TerminalCase
