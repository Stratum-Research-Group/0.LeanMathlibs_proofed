import Foliation.AllRanks.Local.TerminalCase.ThickDataWithRules
import Foliation.AllRanks.Local.TerminalCase.ChartTransportAndRules
import Foliation.AllRanks.Local.TerminalCase.SharpDerivationDenseBounds
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockTranscendence

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Foliation.Statement GoodLocus Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem localEvaluation_mem_intermediateField {A : Subalgebra k Ω} {L : IntermediateField k Ω} {U : Set Ω} {h : Ω} (hA : h ∈ A) (hL : h ∈ L) :
    localEvaluation A (normLeOneIn L) U h ∈ L := by
  classical
  unfold localEvaluation
  split_ifs with hex
  · exact (hex.choose_spec.1 h hA).1
  · exact hL

theorem chart_eqRec_symm_eqRec {K : IntermediateField k Ω} {F : MonomialFrame K} {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T2) :
    (h ▸ (h.symm ▸ c : TowerChart F T1) : TowerChart F T2) = c := by subst h; rfl

theorem existsThickDataWithRulesEmptyBlock_of_l4_DjTSt (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) : ExistsThickDataWithRulesEmptyBlock (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS hTw hz0 zd C hCB hCG hC0 Q hQ
  classical
  have hfree0 : IsStandardDenseData TS.denseBlockDataNoDeriv := hTS.denseBlock_derivationFree
  have hstd : IsStandardFramedSetup S.residueField S.frame := hfree0.std
  have hF : S.frame.IsMonomialFrame := hstd.2
  have hfreej : ∀ j, IsStandardDenseData (TS.denseBlockData j) := fun j => ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem,
    hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep, hTS.denseBlock_derivationFree.z_span, hTS.denseBlock_derivationFree.Rf_isChart⟩
  have hLJ : ∀ j, (TS.denseBlockData j).towerTopField = algClosureInCompletion S.residueField := fun j => DenseDecomposition.towerTopField_eq_Ka_of_no_block (TS.denseBlockData j) (hfreej j) hz0
  obtain ⟨-, hgcl, -, -, -, hmain⟩ := hTS.terminalTower_spec.2
  have hgG : ∀ p, TS.towerShift p ∈ divisibleValueGroup S.residueField := fun p => by
    have hcl : AddSubmonoid.closure (Set.range TS.frame.frameExponent) ≤ (divisibleValueGroup S.residueField).toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (by rintro _ ⟨l, rfl⟩; exact hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup l)
    exact hcl (hgcl p).1

  have hDfKa : ∀ j a, (TS.denseBlockData j).derivationFn a ∈ algClosureInCompletion S.residueField := by
    intro j a
    unfold DenseBlockData.derivationFn derivationToFun
    split_ifs with h
    · exact ((TS.denseBlockData j).derivation ⟨a, h⟩).2
    · exact zero_mem _
  have hLJ0 : TS.denseBlockDataNoDeriv.towerTopField = algClosureInCompletion S.residueField := DenseDecomposition.towerTopField_eq_Ka_of_no_block TS.denseBlockDataNoDeriv hfree0 hz0
  have hxKa : ∀ γ ∈ divisibleValueGroup S.residueField, S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := fun γ hγ => by
    rw [← hLJ0]; exact CodimOne.CurvesInputs.xpow_mem_towerTopField _ hfree0 hγ
  have hRf := hfree0.Rf_isChart
  have hfKa : ∀ j (e : (TS.denseBlockData j).FlatCoordIndex), (TS.denseBlockData j).coeff e ∈ algClosureInCompletion S.residueField := by
    intro j e
    rcases e with i | j' | p
    · exact div_mem (hDfKa _ _) (hxKa _ (hRf.isBaseChart.exponent_mem i))
    · exact hDfKa _ _
    · exact hDfKa _ _
  have hc20 : ∀ j, (TS.denseBlockData j).trdeg = 0 := fun _ => hz0
  have hfO : ∀ j (e : (TS.denseBlockData j).FlatCoordIndex), S.frame.valuePow C * (TS.denseBlockData j).coeff e ∈ normLeOneIn (TS.denseBlockData j).towerTopField := by
    intro j e
    refine ⟨?_, Foliation.AllRanks.Local.TerminalCase.norm_valuePow_mul_le_one hF hCG ((hCB j).2.2 _
      (Set.mem_union_left _ (Set.mem_union_left _ ⟨Sum.inl e, rfl⟩)))⟩
    rw [hLJ j]; exact mul_mem (hxKa C hCG) (hfKa j e)
  have hm1 : ∀ j, ∀ x ∈ (TS.denseBlockData j).coeffDerivativeSet, S.frame.valuePow C * x ∈ (TS.denseBlockData j).denseHenselAlgebra zd := by
    intro j x hx
    rcases hx with (⟨e, rfl⟩ | ⟨⟨e, q⟩, rfl⟩) | ⟨⟨e, q, q'⟩, rfl⟩
    · rcases e with e | l
      · exact mem_Az_of_normLeOneIn (TS.denseBlockData j) (hfO j e)
      · exact (Fin.cast (hc20 j) l).elim0
    · exact (Fin.cast (hc20 j) q).elim0
    · exact (Fin.cast (hc20 j) q).elim0
  have hcf : ∀ j (e : (TS.denseBlockData j).FlatCoordIndex), (TS.denseBlockData j).denseEval zd C ((TS.denseBlockData j).coeff e) ∈ (TS.denseBlockData j).towerTopField := by
    intro j e
    have hO := hfO j e
    have hA : S.frame.valuePow C * (TS.denseBlockData j).coeff e ∈ (TS.denseBlockData j).denseHenselAlgebra zd := mem_Az_of_normLeOneIn (TS.denseBlockData j) (zd := zd) hO
    have h1 : blockEvaluation S.frame (TS.denseBlockData j).towerTopField (TS.denseBlockData j).denseBlock zd (S.frame.valuePow C * (TS.denseBlockData j).coeff e) ∈ (TS.denseBlockData j).towerTopField :=
      localEvaluation_mem_intermediateField hA hO.1
    show S.frame.valuePow (-C) * blockEvaluation S.frame (TS.denseBlockData j).towerTopField (TS.denseBlockData j).denseBlock zd (S.frame.valuePow C * (TS.denseBlockData j).coeff e) ∈ (TS.denseBlockData j).towerTopField
    exact mul_mem (by rw [hLJ j]; exact hxKa _ (neg_mem hCG)) h1
  have hLeq : ∀ j, (TS.denseBlockData j).towerTopField = TS.tower.stageField S.frame TS.tower.numBlocks := fun j =>
    rescaledTower_L hstd TS.tower TS.towerShift hgG TS.tower.numBlocks
  have hDshE : ∀ j, ∃ D : Derivation k (TS.tower.stageField S.frame TS.tower.numBlocks) (TS.tower.stageField S.frame TS.tower.numBlocks),
      ∀ (a : TS.tower.stageField S.frame TS.tower.numBlocks), ((D a : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) = (TS.denseBlockData j).sharpDerivationFn zd C a :=
    fun j => exists_sharpDerivation (TS.denseBlockData j) zd C _ (hLeq j) (hcf j)
  choose Dsh hDsh using hDshE
  have hphi : ∀ i, ((TS.τ₀ + 1 : ℝ) : EReal) ≤ derivationOrderOn (TS.tower.stageField S.frame TS.tower.numBlocks)
      (fun h => S.frame.valuePow (TS.frame.frameExponent i) * TS.frame.frameAnchor i h - ((Dsh i h : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω)) := by
    intro i
    obtain ⟨hDj, -⟩ := hDjT S Ξ TS hTS i
    have h0 : ∀ h : TS.tower.stageField S.frame TS.tower.numBlocks,
        S.frame.valuePow (TS.frame.frameExponent i) * TS.frame.frameAnchor i h - ((Dsh i h : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) = 0 := by
      intro h
      have hmem : (h : Ω) ∈ (TS.denseBlockData i).towerTopField := by rw [hLeq i]; exact h.2
      have hKa' : (h : Ω) ∈ algClosureInCompletion S.residueField := by rw [← hLJ i]; exact hmem
      rw [hDsh i h, Foliation.AllRanks.Local.TerminalCase.sharpDerivationFn_eq_derivationFn_of_towerTopField_eq hstd (TS.denseBlockData i) (hfreej i) (hLJ i) C zd (hCB i) _ hmem]
      have e1 : (TS.denseBlockData i).derivationFn h = TS.frame.scaledFrameAnchor S.frame i h := by
        show derivationToFun (TS.residueFrameDeriv i) h = _
        unfold derivationToFun; rw [dif_pos hKa']; exact hDj ⟨h, hKa'⟩
      rw [e1]
      unfold TerminalFrame.scaledFrameAnchor TerminalFrame.frameAnchor TerminalFrame.scaledFrameMatrix
      rw [Splitting.hat_smul, Derivation.smul_apply, smul_eq_mul, sub_self]
    refine le_iInf fun h => le_iInf fun hne => ?_
    dsimp only
    rw [h0 h]
    have hne' : (h : Ω) ≠ 0 := fun e => hne (Subtype.ext e)
    simp only [addVal, if_neg hne', if_true, EReal.top_sub_coe, le_top]

  let Q1 : RequirementRules (rescaledTower S.frame TS.tower TS.towerShift) := hTw ▸ Q
  have hQ1 : Q1.IsAdmissible S.frame := (isAdmissible_castRules_iff hTw Q).2 hQ
  have hQy := rescaledRules_isAdmissible hstd TS.tower TS.towerShift hgG Q1 hQ1
  obtain ⟨Ry, hRy, hQyM, hLat, hkap, hu, hgam, hD⟩ := hmain TS.baseChart hTS.baseChart_spec.1
    (hTS.baseChart_spec.2.1.trans_le (EReal.coe_le_coe_iff.2 (min_le_left _ _))) Dsh hphi _ hQy
  have hrhoG : ∀ p, Ry.radius p ∈ divisibleValueGroup S.residueField := fun p => ((hRy.isBlockData p.1) p.2).2.1
  have hgl : ∀ p, TS.towerShift p ∈ Ry.lattice := fun p => by
    have hcl : AddSubmonoid.closure (Set.range TS.frame.frameExponent) ≤ Ry.lattice.toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (by rintro _ ⟨l, rfl⟩; exact hgam l)
    exact hcl (hgcl p).1
  have hc0 : (rescaledChart Ry TS.towerShift).IsTowerChart := (rescaledChart_isChart hstd TS.tower Ry TS.towerShift hgG hgl).2 hRy
  have hQ10 : Q1.Meets (rescaledChart Ry TS.towerShift) := (rescaledRules_meets hstd TS.tower Ry TS.towerShift hgG hrhoG Q1).1 hQyM
  exact ⟨hm1, hTw.symm ▸ (rescaledChart Ry TS.towerShift), Ry, Dsh, (isChart_cast_symm_iff hTw _).2 hc0, (meets_castChart_symm_iff hTw Q _).2 hQ10,
    chart_eqRec_symm_eqRec hTw _, ⟨hRy, hLat, hkap, hu, hgam, hD⟩, hDsh⟩

end Foliation.AllRanks.Local.TerminalCase
