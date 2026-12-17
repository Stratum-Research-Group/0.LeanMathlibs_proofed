import Foliation.AllRanks.Local.TerminalCase.ResidueMatrixTerminalData

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.LocalToGlobal GoodLocus Splitting Statement Matrix
open Curves.Local.NormalModule
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def ChartRowsForSimplicity : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart →
    ∃ (bl : ChartParamIndex S → ℕ) (e0 : {q // bl q = 0} ≃ Fin S.frame.valueRank ⊕ Fin S.numRoots) (e2 : {q // bl q = 2} ≃ Fin S.denseBlockLength)
      (e3 : {q // bl q = 3} ≃ Fin (S.dim - S.numRoots)),
      (∀ q, bl q ≤ 3) ∧
      (∀ q : Fin S.frame.residueTrdeg, ∃ f ∈ CS.finalChart, ∀ m, residueInKappa S.frame (S.residueEval (TS.frameDeriv m f)) =
        residueInKappa S.frame (TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame m) q)) ∧
      (∀ m q, ‖TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame m) q‖ ≤ 1) ∧
      (∀ m i, ‖TS.frame.logDerivOfMonomial S.frame m (CS.chart.exponent i)‖ ≤ 1) ∧
      (∀ m (i : Fin S.numRoots), ‖TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame m) i‖ ≤ 1) ∧
      (∀ m, ‖TS.frame.logDerivOfMonomial S.frame m CS.denseExponent‖ ≤ 1) ∧ (∀ m, ‖TS.frame.logDerivOfMonomial S.frame m CS.completionExponent‖ ≤ 1) ∧
      (∀ m, ‖TS.frame.logDerivOfMonomial S.frame m (2 * CS.completionExponent)‖ ≤ 1) ∧
      ∀ A : Fin TS.ρ → Matrix (ChartParamIndex S) (ChartParamIndex S) E, (∀ m q q', A m q q' ∈ CS.finalChart) →
        (∀ m q, TS.frameDeriv m (chartParam S CS.chart (TS.chartExponents CS.completionExponent) q) -
          ∑ q', A m q q' * chartParam S CS.chart (TS.chartExponents CS.completionExponent) q' ∈ S.maxIdealSqSet CS.finalChart) → ∀ m,
        (∀ q q', bl q < bl q' → residueInKappa S.frame (S.residueEval (A m q q')) = 0) ∧
        (∀ q q' : {q // bl q = 0}, residueInKappa S.frame (S.residueEval (A m q q')) =
          if q = q' then
            (match e0 q with
              | .inl i => residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m (CS.chart.exponent i))
              | .inr i => residueInKappa S.frame (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame m) i - TS.frame.logDerivOfMonomial S.frame m (2 * CS.completionExponent)))
          else 0) ∧
        (∀ q q' : {q // bl q = 2}, residueInKappa S.frame (S.residueEval (A m q q')) =
          residueInKappa S.frame (TS.adaptedConnMatrix₁ m (e2 q) (e2 q')) - if q = q' then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m CS.denseExponent) else 0) ∧
        (∀ q q' : {q // bl q = 3}, residueInKappa S.frame (S.residueEval (A m q q')) =
          residueInKappa S.frame (TS.adaptedConnMatrix₂ m (e3 q) (e3 q')) - if q = q' then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m CS.completionExponent) else 0)

section H

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem residueInKappa_sum_residueCoordAlgClosure_mul (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1) (hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1)
    {ρ : ℕ} {w : Fin ρ → Ω} (hw : ∀ m, w m ∈ residueCoordAlgClosure F) {a : Fin ρ → Ω} (ha : ∀ m, ‖a m‖ ≤ 1) :
    ‖∑ m, w m * a m‖ ≤ 1 ∧ residueInKappa F (∑ m, w m * a m) = ∑ m, w m * residueInKappa F (a m) := by
  have hwa : ∀ m ∈ Finset.univ, ‖w m * a m‖ ≤ 1 := fun m _ => by
    rw [norm_mul]; exact mul_le_one₀ (norm_le_one_of_mem_residueCoordAlgClosure hk1 (hw m)) (norm_nonneg _) (ha m)
  refine ⟨norm_sum_le_one hk1 hk2 _ _ hwa, ?_⟩
  rw [residueInKappa_sum hk1 hk2 _ _ hwa]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [residueInKappa_mul hk1 hk2 (norm_le_one_of_mem_residueCoordAlgClosure hk1 (hw m)) (ha m), residueInKappa_of_mem hk1 (hw m)]

theorem not_isNilpotent_of_diagonal_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Ω) (hoff : ∀ i j, i ≠ j → M i j = 0)
    (q : n) (hq : M q q ≠ 0) : ¬ IsNilpotent M := by
  have hM : M = Matrix.diagonal (fun i => M i i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [hoff i j h, Matrix.diagonal_apply_ne _ h]
  rintro ⟨n0, hn⟩
  rw [hM, Matrix.diagonal_pow] at hn
  have := congrFun (congrFun hn q) q
  rw [Matrix.diagonal_apply_eq, Matrix.zero_apply] at this
  exact hq (IsNilpotent.eq_zero ⟨n0, this⟩)

end H

theorem el_vecMul_eq_sum {Ξ : Type} [AddCommGroup Ξ] {K : IntermediateField k Ω} (F : MonomialFrame K) (D : TerminalCoordData k Ω Ξ)
    (fr : TerminalFrame D) (w : Fin D.algebroid.ρ → Ω) (γ : ℝ) :
    D.algebroid.anchor (w ᵥ* fr.scaledFrameMatrix F) (F.valuePow γ) / F.valuePow γ = ∑ m, w m * fr.logDerivOfMonomial F m γ := by
  rw [hat_vecMul, derivation_finsetSum_apply'', Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Derivation.smul_apply, smul_eq_mul, TerminalFrame.logDerivOfMonomial, TerminalFrame.scaledFrameAnchor, TerminalFrame.scaledFrameMatrix]
  ring

theorem transcendentalCoordCoeff_vecMul_eq_sum {Ξ : Type} [AddCommGroup Ξ] {K : IntermediateField k Ω} (F : MonomialFrame K) (D : TerminalCoordData k Ω Ξ)
    (fr : TerminalFrame D) (w : Fin D.algebroid.ρ → Ω) (q : Fin F.residueTrdeg) :
    D.transcendentalCoordCoeff F (w ᵥ* fr.scaledFrameMatrix F) q = ∑ m, w m * D.transcendentalCoordCoeff F (fr.scaledFrameMatrix F m) q := by
  simp only [TerminalCoordData.transcendentalCoordCoeff]
  rw [hat_vecMul, derivation_finsetSum_apply'']
  rfl

theorem abarX_vecMul_eq_sum (A : AlgebroidData k Ω) (w : Fin A.ρ → Ω) (P : Matrix (Fin A.ρ) (Fin A.ρ) Ω) (i : Fin A.numBoundary) :
    A.boundaryCoeffApply (w ᵥ* P) i = ∑ m, w m * A.boundaryCoeffApply (P m) i := by
  simp only [AlgebroidData.boundaryCoeffApply, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

def reversedBlockEquiv {n : Type*} (bl : n → ℕ) (hbl : ∀ q, bl q ≤ 3) (β : ℕ) (hβ : β ≤ 3) :
    {q // 3 - bl q = β} ≃ {q // bl q = 3 - β} :=
  Equiv.subtypeEquivRight fun q => by have := hbl q; omega

theorem residueMatrixCombinationNotNilpotent_of_chartRows (hbr : ChartRowsForSimplicity (k := k) (Ω := Ω) (E := E)) : ResidueMatrixCombinationNotNilpotent (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hTS CS hCS A hAR hArep w hw hw0 hcond
  obtain ⟨bl, e0, e2, e3, hbl3, htq, hbI, helI, habI, hMI, hM'I, hM2I, hblk⟩ := hbr S Ξ TS hTS CS hCS
  have hb := hblk A hAR hArep
  have hStd : IsStandardFramedSetup S.residueField S.frame := hTS.isStdG.toIsStandardRings.frame_standard
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hStd.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hStd.1.2.2 hStd.2 ha
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set N := ∑ m, w m • (A m).map (fun a => residueInKappa S.frame (S.residueEval a)) with hN
  have hNapp : ∀ q q', N q q' = ∑ m, w m * residueInKappa S.frame (S.residueEval (A m q q')) := fun q q' => by
    simp [hN, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
  set X := w ᵥ* TS.frame.scaledFrameMatrix S.frame with hX
  set b : ChartParamIndex S → ℕ := fun q => 3 - bl q with hbdef

  have hBT : N.BlockTriangular b := by
    intro q q' hlt
    have h1 := hbl3 q; have h2 := hbl3 q'
    have hlt' : bl q < bl q' := by simp only [hbdef] at hlt; omega
    rw [hNapp]
    exact Finset.sum_eq_zero fun m _ => by rw [(hb m).1 q q' hlt', MulZeroClass.mul_zero]

  have hbX : ∀ q, ‖TS.toCoordData.algebroid.anchor X (S.frame.residueCoord q)‖ < 1 := by
    intro q
    obtain ⟨f, hf, hfm⟩ := htq q
    have h0 := hcond f hf
    have e : TS.toCoordData.algebroid.anchor X (S.frame.residueCoord q) = ∑ m, w m * TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame m) q := transcendentalCoordCoeff_vecMul_eq_sum S.frame TS.toCoordData TS.frame w q
    obtain ⟨hI, hr⟩ := residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw (hbI · q)
    rw [e]
    rw [← residueInKappa_eq_zero_iff hk1 hk2 hI, hr, ← h0]
    exact Finset.sum_congr rfl fun m _ => by rw [hfm m]

  have hoff0 : ∀ i j : {q // b q = 3}, i ≠ j → N.toSquareBlock b 3 i j = 0 := by
    intro i j hij
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
    rw [hNapp]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hi : bl i.1 = 0 := by have := i.2; have := hbl3 i.1; simp only [hbdef] at *; omega
    have hj : bl j.1 = 0 := by have := j.2; have := hbl3 j.1; simp only [hbdef] at *; omega
    have := (hb m).2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
    rw [if_neg (show ¬ ((⟨i.1, hi⟩ : {q // bl q = 0}) = ⟨j.1, hj⟩) from
      fun h => hij (Subtype.ext (Subtype.mk.inj h)))] at this
    rw [this, MulZeroClass.mul_zero]
  have hdiag0 : ∀ (q : {q // bl q = 0}) (hq : b q.1 = 3),
      N.toSquareBlock b 3 ⟨q.1, hq⟩ ⟨q.1, hq⟩ = ∑ m, w m * (match e0 q with
        | .inl i => residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m (CS.chart.exponent i))
        | .inr i => residueInKappa S.frame (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame m) i - TS.frame.logDerivOfMonomial S.frame m (2 * CS.completionExponent))) := by
    intro q hq
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
    rw [hNapp]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := (hb m).2.1 q q
    rw [if_pos rfl] at this
    rw [this]
  have hq0 : ∀ q : {q // bl q = 0}, b q.1 = 3 := fun q => by simp only [hbdef]; rw [q.2]

  have fin0 : ∀ q : {q // bl q = 0}, N.toSquareBlock b 3 ⟨q.1, hq0 q⟩ ⟨q.1, hq0 q⟩ ≠ 0 → ¬ IsNilpotent N := by
    intro q hq
    exact not_isNilpotent_of_block b hBT 3 (not_isNilpotent_of_diagonal_ne_zero _ hoff0 _ hq)
  by_cases hφ0 : (0 : EReal) < derivationOrderOn (frameFieldAlgClosure S.frame) (fun h => TS.toCoordData.algebroid.anchor X h)
  · have helM : ‖TS.toCoordData.algebroid.anchor X (S.frame.valuePow CS.denseExponent) / S.frame.valuePow CS.denseExponent‖ < 1 := by
      have hMG : CS.denseExponent ∈ divisibleValueGroup S.residueField := hCS.denseExponent_mem_divisibleValueGroup
      have hz0 := hStd.2.valuePow_ne_zero _ hMG
      have := norm_lt_of_nu_sub hz0 (lt_of_lt_of_le hφ0 (Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem (xpow_mem_frameFieldAlgClosure hStd.2 hMG) hz0))
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hz0)).2 this
    have hel2M' : ‖TS.toCoordData.algebroid.anchor X (S.frame.valuePow (2 * CS.completionExponent)) / S.frame.valuePow (2 * CS.completionExponent)‖ < 1 := by
      have hMG : 2 * CS.completionExponent ∈ divisibleValueGroup S.residueField := by
        have : (2 : ℝ) * CS.completionExponent = (2 : ℚ) • CS.completionExponent := by rw [Rat.smul_def]; norm_num
        rw [this]; exact Submodule.smul_mem _ _ hCS.completionExponent_mem_divisibleValueGroup
      have hz0 := hStd.2.valuePow_ne_zero _ hMG
      have := norm_lt_of_nu_sub hz0 (lt_of_lt_of_le hφ0 (Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem (xpow_mem_frameFieldAlgClosure hStd.2 hMG) hz0))
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hz0)).2 this
    have helM' : ‖TS.toCoordData.algebroid.anchor X (S.frame.valuePow CS.completionExponent) / S.frame.valuePow CS.completionExponent‖ < 1 := by
      have hMG : CS.completionExponent ∈ divisibleValueGroup S.residueField := hCS.completionExponent_mem_divisibleValueGroup
      have hz0 := hStd.2.valuePow_ne_zero _ hMG
      have := norm_lt_of_nu_sub hz0 (lt_of_lt_of_le hφ0 (Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem (xpow_mem_frameFieldAlgClosure hStd.2 hMG) hz0))
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hz0)).2 this
    by_cases hab : ∀ i, (0 : EReal) < addVal (TS.toCoordData.algebroid.boundaryCoeffApply X i)
    ·
      have hcore := not_isNilpotent_residue_terminal TS hTS hw hw0 hφ0 hab

      have hrM : ∑ m, w m * residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m CS.denseExponent) = 0 := by
        obtain ⟨hI, hr⟩ := residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw hMI
        have e : TS.toCoordData.algebroid.anchor X (S.frame.valuePow CS.denseExponent) / S.frame.valuePow CS.denseExponent = ∑ m, w m * TS.frame.logDerivOfMonomial S.frame m CS.denseExponent :=
          el_vecMul_eq_sum S.frame TS.toCoordData TS.frame w CS.denseExponent
        rw [← hr, ← e]
        exact (residueInKappa_eq_zero_iff hk1 hk2 helM.le).2 helM
      have hrM' : ∑ m, w m * residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m CS.completionExponent) = 0 := by
        obtain ⟨hI, hr⟩ := residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw hM'I
        have e : TS.toCoordData.algebroid.anchor X (S.frame.valuePow CS.completionExponent) / S.frame.valuePow CS.completionExponent = ∑ m, w m * TS.frame.logDerivOfMonomial S.frame m CS.completionExponent :=
          el_vecMul_eq_sum S.frame TS.toCoordData TS.frame w CS.completionExponent
        rw [← hr, ← e]
        exact (residueInKappa_eq_zero_iff hk1 hk2 helM'.le).2 helM'
      rcases hcore with h1 | h2
      ·
        set σ : {q // b q = 1} ≃ Fin S.denseBlockLength := (reversedBlockEquiv bl hbl3 1 (by norm_num)).trans e2 with hσ
        have hblock : N.toSquareBlock b 1 =
            Matrix.reindex σ.symm σ.symm ((∑ m, w m • TS.adaptedConnMatrix₁ m).map (residueInKappa S.frame)) := by
          ext i j
          simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hNapp]
          have hi : bl i.1 = 2 := by have := i.2; have := hbl3 i.1; simp only [hbdef] at *; omega
          have hj : bl j.1 = 2 := by have := j.2; have := hbl3 j.1; simp only [hbdef] at *; omega
          have e : ∀ m, residueInKappa S.frame (S.residueEval (A m i.1 j.1)) = residueInKappa S.frame (TS.adaptedConnMatrix₁ m (e2 ⟨i.1, hi⟩) (e2 ⟨j.1, hj⟩)) -
              if (⟨i.1, hi⟩ : {q // bl q = 2}) = ⟨j.1, hj⟩ then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m CS.denseExponent) else 0 :=
            fun m => (hb m).2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
          simp only [e, _root_.mul_sub, Finset.sum_sub_distrib]
          obtain ⟨hI, hr⟩ := residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw (fun m => hTS.adaptedConnMatrix₁_integral m (e2 ⟨i.1, hi⟩) (e2 ⟨j.1, hj⟩))
          rw [← hr]
          have hσi : σ i = e2 ⟨i.1, hi⟩ := rfl
          have hσj : σ j = e2 ⟨j.1, hj⟩ := rfl
          rw [hσi, hσj]
          split_ifs
          · rw [hrM, sub_zero]
          · simp
        intro hnil
        refine not_isNilpotent_of_block b hBT 1 ?_ hnil
        rw [hblock]
        intro hn
        apply h1
        have := hn.map (Matrix.reindexAlgEquiv Ω Ω σ).toRingHom
        simpa [Matrix.reindex_apply] using this
      ·
        set σ : {q // b q = 0} ≃ Fin (S.dim - S.numRoots) := (reversedBlockEquiv bl hbl3 0 (by norm_num)).trans e3 with hσ
        have hblock : N.toSquareBlock b 0 =
            Matrix.reindex σ.symm σ.symm ((∑ m, w m • TS.adaptedConnMatrix₂ m).map (residueInKappa S.frame)) := by
          ext i j
          simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hNapp]
          have hi : bl i.1 = 3 := by have := i.2; have := hbl3 i.1; simp only [hbdef] at *; omega
          have hj : bl j.1 = 3 := by have := j.2; have := hbl3 j.1; simp only [hbdef] at *; omega
          have e : ∀ m, residueInKappa S.frame (S.residueEval (A m i.1 j.1)) = residueInKappa S.frame (TS.adaptedConnMatrix₂ m (e3 ⟨i.1, hi⟩) (e3 ⟨j.1, hj⟩)) -
              if (⟨i.1, hi⟩ : {q // bl q = 3}) = ⟨j.1, hj⟩ then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m CS.completionExponent) else 0 :=
            fun m => (hb m).2.2.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩
          simp only [e, _root_.mul_sub, Finset.sum_sub_distrib]
          obtain ⟨hI, hr⟩ := residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw (fun m => hTS.adaptedConnMatrix₂_integral m (e3 ⟨i.1, hi⟩) (e3 ⟨j.1, hj⟩))
          rw [← hr]
          have hσi : σ i = e3 ⟨i.1, hi⟩ := rfl
          have hσj : σ j = e3 ⟨j.1, hj⟩ := rfl
          rw [hσi, hσj]
          split_ifs
          · rw [hrM', sub_zero]
          · simp
        intro hnil
        refine not_isNilpotent_of_block b hBT 0 ?_ hnil
        rw [hblock]
        intro hn
        apply h2
        have := hn.map (Matrix.reindexAlgEquiv Ω Ω σ).toRingHom
        simpa [Matrix.reindex_apply] using this
    ·
      push_neg at hab
      obtain ⟨i, hi⟩ := hab
      have eab : TS.toCoordData.algebroid.boundaryCoeffApply X i = ∑ m, w m * TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame m) i := abarX_vecMul_eq_sum TS.toCoordData.algebroid w _ i
      have hIab : ‖TS.toCoordData.algebroid.boundaryCoeffApply X i‖ ≤ 1 := by
        rw [eab]; exact (residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw (habI · i)).1
      have h1 : ‖TS.toCoordData.algebroid.boundaryCoeffApply X i‖ = 1 := by
        have h' : ¬ ‖TS.toCoordData.algebroid.boundaryCoeffApply X i‖ < 1 := by rw [norm_lt_one_iff_nu]; exact not_lt.2 hi
        linarith [not_lt.1 h']
      set q := e0.symm (.inr i) with hqdef
      apply fin0 q
      rw [hdiag0 q (hq0 q)]
      have hq : e0 q = .inr i := by rw [hqdef, Equiv.apply_symm_apply]
      simp only [hq]
      have hI : ∀ m, ‖TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame m) i - TS.frame.logDerivOfMonomial S.frame m (2 * CS.completionExponent)‖ ≤ 1 := fun m =>
        le_trans (by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]))
          (max_le (habI m i) (hM2I m))
      obtain ⟨hI', hr⟩ := residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw hI
      rw [← hr]
      have e : ∑ m, w m * (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame m) i - TS.frame.logDerivOfMonomial S.frame m (2 * CS.completionExponent)) =
          TS.toCoordData.algebroid.boundaryCoeffApply X i - TS.toCoordData.algebroid.anchor X (S.frame.valuePow (2 * CS.completionExponent)) / S.frame.valuePow (2 * CS.completionExponent) := by
        have eel : TS.toCoordData.algebroid.anchor X (S.frame.valuePow (2 * CS.completionExponent)) / S.frame.valuePow (2 * CS.completionExponent) =
            ∑ m, w m * TS.frame.logDerivOfMonomial S.frame m (2 * CS.completionExponent) := el_vecMul_eq_sum S.frame TS.toCoordData TS.frame w (2 * CS.completionExponent)
        rw [eab, eel, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      have hsm2 : ‖-(TS.toCoordData.algebroid.anchor X (S.frame.valuePow (2 * CS.completionExponent)) / S.frame.valuePow (2 * CS.completionExponent))‖ < 1 := by
        rw [norm_neg]; exact hel2M'
      have hn1 : ‖TS.toCoordData.algebroid.boundaryCoeffApply X i - TS.toCoordData.algebroid.anchor X (S.frame.valuePow (2 * CS.completionExponent)) / S.frame.valuePow (2 * CS.completionExponent)‖ = 1 := by
        rw [sub_eq_add_neg]; exact norm_add_eq_of_lt h1 hsm2
      rw [e, Ne, residueInKappa_eq_zero_iff hk1 hk2 hn1.le, hn1]
      exact lt_irrefl _
  ·
    have hsm : ¬ ∀ i, ‖TS.toCoordData.algebroid.anchor X (S.frame.valuePow (CS.chart.exponent i)) / S.frame.valuePow (CS.chart.exponent i)‖ < 1 := by
      intro hsm
      exact hφ0 (derivationOrderOn_pos_of_small_logDeriv hStd _ CS.chart.toBaseChart (hCS.meetsRules.1.1.isBaseChart) hsm hbX)
    push_neg at hsm
    obtain ⟨i, hi⟩ := hsm
    have eel : TS.toCoordData.algebroid.anchor X (S.frame.valuePow (CS.chart.exponent i)) / S.frame.valuePow (CS.chart.exponent i) =
        ∑ m, w m * TS.frame.logDerivOfMonomial S.frame m (CS.chart.exponent i) := el_vecMul_eq_sum S.frame TS.toCoordData TS.frame w (CS.chart.exponent i)
    have hI : ‖TS.toCoordData.algebroid.anchor X (S.frame.valuePow (CS.chart.exponent i)) / S.frame.valuePow (CS.chart.exponent i)‖ ≤ 1 := by
      rw [eel]; exact (residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw (helI · i)).1
    have h1 : ‖TS.toCoordData.algebroid.anchor X (S.frame.valuePow (CS.chart.exponent i)) / S.frame.valuePow (CS.chart.exponent i)‖ = 1 := le_antisymm hI hi
    set q := e0.symm (.inl i) with hqdef
    apply fin0 q
    rw [hdiag0 q (hq0 q)]
    have hq : e0 q = .inl i := by rw [hqdef, Equiv.apply_symm_apply]
    simp only [hq]
    obtain ⟨hI', hr⟩ := residueInKappa_sum_residueCoordAlgClosure_mul hk1 hk2 hw (helI · i)
    rw [← hr, ← eel, Ne, residueInKappa_eq_zero_iff hk1 hk2 hI, h1]
    exact lt_irrefl _

theorem isStronglyGood_closedPoint_of_chartRows (hP5 : FrameDerivInChartLattice (k := k) (Ω := Ω) (E := E)) (hbr : ChartRowsForSimplicity (k := k) (Ω := Ω) (E := E)) :
    FrameSpanIsSG (k := k) (Ω := Ω) (E := E) :=
  isStronglyGood_closedPoint_of_residueMatrix hP5 (residueMatrixCombinationNotNilpotent_of_chartRows hbr)

end Foliation.AllRanks.Local.TerminalCase
