import Foliation.AllRanks.Local.TerminalCase.AdmissibleChartDFree
import Foliation.AllRanks.Local.TerminalCase.Statement.ChartData
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockAnyDerivationProofs

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement DenseDecomposition Foliation.AllRanks.Local.DenseDecomposition Local.Statement Curves.LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ]

theorem data_k1_le_of_c3_DFree {K : IntermediateField k Ω} {F : MonomialFrame K} (S0 : DenseBlockData F) (hS : IsStandardDenseData S0) : S0.baseWithTower ≤ K := by
  have hf := hS.std.2
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact hf.valueCoord_mem i
  · exact hf.residueCoord_mem j
  · exact hS.tower_mem p

theorem xpow_mul_mem_normLeOneIn_ka_of_isCoeffBound {K : IntermediateField k Ω} {F : MonomialFrame K} (S0 : DenseBlockData F) (hS : IsStandardDenseData S0) {C : ℝ}
    (hC : S0.IsCoeffBound C) {h : Ω} (hh : h ∈ S0.coeffDerivativeSet) : F.valuePow C * h ∈ normLeOneIn (algClosureInCompletion K) := by
  have hF := hS.std.2
  refine ⟨mul_mem (hF.valuePow_mem C hC.1) (S0.coeffDerivativeSet_subset_Ka hh), ?_⟩
  rw [norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF hC.1]
  have := (coe_le_nu_iff' h (-C)).1 (hC.2.2 h hh)
  rw [neg_neg] at this
  calc Real.exp (-C) * ‖h‖ ≤ Real.exp (-C) * Real.exp C := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

theorem exists_zData_of_isTerminalSettingData (TS : Statement.TerminalSettingData S Ξ) (hT : TS.IsTerminalSettingData) (hc2 : 0 < S.denseBlockLength) (C : ℝ)
    (hCB : ∀ j, (TS.denseBlockData j).IsCoeffBound C) (Top : Finset Ω) (hTop : (↑Top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField)) (M1 : ℝ) :
    ∃ (M : ℝ) (zd : BlockData Ω S.denseBlockLength), M ∈ divisibleValueGroup S.residueField ∧ M1 ≤ M ∧ (∀ i, zd.radius i = M - TS.adaptedExponent₁ i) ∧
      TS.denseBlockDataNoDeriv.IsValidDenseData zd ∧ (∀ i, zd.center i ∈ henselizationField S.residueField) ∧
      (∀ j, ∀ x ∈ (TS.denseBlockData j).coeffDerivativeSet, S.frame.valuePow C * x ∈ (TS.denseBlockData j).denseHenselAlgebra zd) ∧ (↑Top : Set Ω) ⊆ TS.denseBlockDataNoDeriv.denseHenselAlgebra zd := by
  classical
  set S0 := TS.denseBlockDataNoDeriv with hS0
  have hfree : IsStandardDenseData S0 := hT.denseBlock_derivationFree
  have hF : S.frame.IsMonomialFrame := hfree.std.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hL3, -, hLF1, -, -, -, -, -, -, -, -, -, -, -, -, -, hC15, -,
    -, -, -, -, -, -, hB, -⟩ := allStatements_of_std S.residueField S.frame hfree.std
  have hL1 : S0.IsInfiniteBreadthBlock := Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame S0 hfree hc2

  let U : Finset Ω := Top ∪ Finset.univ.biUnion (fun j => (TS.denseBlockData j).scaledCoeffDerivativeSet C)
  have hfreej : ∀ j, IsStandardDenseData (TS.denseBlockData j) := fun j => ⟨hT.denseBlock_derivationFree.std, hT.denseBlock_derivationFree.maxThick, hT.denseBlock_derivationFree.tower_mem,
    hT.denseBlock_derivationFree.z_mem, hT.denseBlock_derivationFree.z_indep, hT.denseBlock_derivationFree.z_span, hT.denseBlock_derivationFree.Rf_isChart⟩
  have hU : (↑U : Set Ω) ⊆ normLeOneIn (relAlgClosureAdjoin S0.towerTopField (Set.range S0.denseBlock)) := by
    have e : relAlgClosureAdjoin S0.towerTopField (Set.range S0.denseBlock) = algClosureInCompletion S.residueField := by
      rw [← S0.tower.L_snoc_J S0.denseBlock S.frame]; exact hL1.2.2
    rw [e]
    intro x hx
    rw [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact hTop hx
    · rw [Finset.coe_biUnion, Set.mem_iUnion₂] at hx
      obtain ⟨j, -, hx⟩ := hx
      unfold DenseBlockData.scaledCoeffDerivativeSet at hx
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      exact xpow_mul_mem_normLeOneIn_ka_of_isCoeffBound (TS.denseBlockData j) (hfreej j) (hCB j) hh
  obtain ⟨g0, -, rho1, hLF⟩ := hLF1 S0.towerTopField (isBaseField_towerTopField_of_dFree S0 hfree) S0.denseBlock hL1.1 U hU

  obtain ⟨a0, haK, ha0, ha1⟩ := hfree.std.1.2.2.exists_norm_ne_one
  have hv : addValReal a0 ∈ divisibleValueGroup S.residueField := Submodule.subset_span ⟨a0, ⟨haK, ha0⟩, rfl⟩
  have hv0 : addValReal a0 ≠ 0 := by
    unfold addValReal
    intro h
    have : Real.log ‖a0‖ = 0 := by linarith
    rcases Real.log_eq_zero.mp this with h' | h' | h'
    · exact ha0 (norm_eq_zero.mp h')
    · exact ha1 h'
    · linarith [norm_nonneg a0]
  obtain ⟨γ, hγ, hγ0⟩ : ∃ γ ∈ divisibleValueGroup S.residueField, 0 < γ := by
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact ⟨-addValReal a0, Submodule.neg_mem _ hv, by linarith⟩
    · exact ⟨addValReal a0, hv, h⟩
  set Bd : ℝ := |M1| + |rho1| + ∑ i, |TS.adaptedExponent₁ i| + 1 with hBd
  obtain ⟨N, hN⟩ := exists_nat_ge (Bd / γ)
  have hNγ : Bd ≤ (N : ℝ) * γ := by rwa [div_le_iff₀ hγ0] at hN
  set M : ℝ := (N : ℝ) * γ with hMdef
  have hMG : M ∈ divisibleValueGroup S.residueField := by
    have : ((N : ℚ) • γ) = (N : ℝ) * γ := by rw [Rat.smul_def]; push_cast; ring
    rw [hMdef, ← this]; exact Submodule.smul_mem _ _ hγ
  have hsum : ∀ i, |TS.adaptedExponent₁ i| ≤ ∑ i, |TS.adaptedExponent₁ i| := fun i =>
    Finset.single_le_sum (f := fun i => |TS.adaptedExponent₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hrho1 : ∀ i, rho1 < M - TS.adaptedExponent₁ i := by
    intro i
    have := le_abs_self (TS.adaptedExponent₁ i); have := le_abs_self rho1; have := abs_nonneg M1
    linarith [hsum i]

  have hdense := hC15.2.1 S0.tower hfree.maxThick
  have hcen : ∀ i, ∃ a ∈ S0.towerTopField, a ∈ henselizationField S.residueField ∧ (((M - TS.adaptedExponent₁ i : ℝ)) : EReal) < addVal (S.denseBlock i - a) := by
    intro i
    obtain ⟨b, hb1, hb2⟩ := Metric.dense_iff.1 hdense (S.denseBlock i) (Real.exp (-(M - TS.adaptedExponent₁ i))) (Real.exp_pos _)
    have hbn : ‖S.denseBlock i - b‖ < Real.exp (-(M - TS.adaptedExponent₁ i)) := by
      rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hb1; exact hb1
    have hnu : (((M - TS.adaptedExponent₁ i : ℝ)) : EReal) < addVal (S.denseBlock i - b) := (coe_lt_nu_iff' _ _).2 hbn
    obtain ⟨a', ha', ha'K, hle⟩ := hL3.2 S0.towerTopField S0.baseWithTower (isBaseField_towerTopField_of_dFree S0 hfree)
      (data_k1_le_of_c3_DFree S0 hfree) (towerTopField_eq_relAlgClosure_baseWithTower S0 hfree hB) (S.denseBlock i) (subset_closure (hfree.z_mem i)) b hb2
    exact ⟨a', ha', ha'K, hnu.trans_le hle⟩
  choose a ha1 ha2 ha3 using hcen
  let zd : BlockData Ω S.denseBlockLength := ⟨a, fun i => M - TS.adaptedExponent₁ i⟩
  have hzd : S0.IsValidDenseData zd := fun t => ⟨ha1 t, sub_mem hMG (hT.adaptedExponent₁_mem_divisibleValueGroup t), ha3 t⟩
  have hfine : IsFineForThresholds S0.towerTopField S0.denseBlock zd g0 rho1 := fun t =>
    ⟨fun hne => absurd (hL1.2.1 t) hne, fun _ => hrho1 t⟩
  have hUA : (↑U : Set Ω) ⊆ S0.denseHenselAlgebra zd := hLF zd hzd hfine
  refine ⟨M, zd, hMG, ?_, fun i => rfl, hzd, ha2, fun j x hx => ?_, fun x hx => hUA ?_⟩
  · have := le_abs_self M1; have := abs_nonneg rho1
    have : 0 ≤ ∑ i, |TS.adaptedExponent₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · refine hUA (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩)))
    exact (TS.denseBlockData j).xpow_mul_mem_scaledCoeffDerivativeSet hx
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))

end Foliation.AllRanks.Local.TerminalCase
