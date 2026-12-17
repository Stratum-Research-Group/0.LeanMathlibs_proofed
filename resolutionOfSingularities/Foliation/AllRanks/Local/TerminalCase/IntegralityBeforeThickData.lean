import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.TerminalCase.AdmissibleChartDFree
import Foliation.AllRanks.Local.TerminalCase.ConnectionMatrixOfDelta
import Foliation.AllRanks.Local.TerminalCase.TowerRescaling

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement DenseDecomposition Foliation.AllRanks.Local.DenseDecomposition Local.Statement Splitting Curves.LocalToGlobal

section Gen

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem gauge_monomialDiagonal_apply (hF : F.IsMonomialFrame) (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω)
    (lam : Fin q → ℝ) (hlam : ∀ i, lam i ∈ divisibleValueGroup K) (i l : Fin q) :
    Statement.gaugeTransform D B (Statement.monomialDiagonal F lam) i l = F.valuePow (lam i - lam l) * B i l +
      (if i = l then D (F.valuePow (lam i)) / F.valuePow (lam i) else 0) := by
  classical
  have hne : ∀ i, F.valuePow (lam i) ≠ 0 := fun i => hF.valuePow_ne_zero _ (hlam i)
  have hinv : (Statement.monomialDiagonal F lam)⁻¹ = Matrix.diagonal (fun i => (F.valuePow (lam i))⁻¹) := by
    apply Matrix.inv_eq_left_inv
    unfold Statement.monomialDiagonal
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin q) (α := Ω) using 2
    funext i'
    exact inv_mul_cancel₀ (hne i')
  unfold Statement.gaugeTransform
  rw [hinv, Matrix.mul_diagonal, Matrix.add_apply]
  unfold Statement.monomialDiagonal entrywiseDeriv
  rw [Matrix.diagonal_mul, Matrix.diagonal_apply, Curves.Local.NormalModule.xpow_sub_of_mem_divisibleValueGroup hF (hlam i) (hlam l)]
  split_ifs with h
  · subst h; field_simp; ring
  · rw [map_zero]; ring

theorem norm_derivation_apply_le_of_phi_nonneg (θ : Derivation k Ω Ω) (hφ : 0 ≤ derivationOrder θ) (h : Ω) : ‖θ h‖ ≤ ‖h‖ := by
  by_cases h0 : h = 0
  · rw [h0, map_zero]
  have h1 := phi_add_nu_le θ h
  have h3 : (0 : EReal) + addVal h ≤ derivationOrder θ + addVal h := by gcongr
  rw [zero_add] at h3
  have h2 : addVal h ≤ addVal (θ h) := le_trans h3 h1
  rw [nu_eq_neg_log_norm h0] at h2
  have := (coe_le_nu_iff' (θ h) _).1 h2
  rwa [neg_neg, Real.exp_log (norm_pos_iff.2 h0)] at this

theorem norm_le_exp_neg_of_inXPowMulChart (S : DenseBlockData F) (hF : F.IsMonomialFrame) (hL7 : ChartRingsRegularHenselisation K F) (hTz : S.towerSnocDense.IsBlockTower F)
    {c : TowerChart F S.towerSnocDense} (hc : c.IsTowerChart) {N : ℝ} (hN : N ∈ divisibleValueGroup K) {h : Ω} (H : S.InXPowMulChart c N h) :
    ‖h‖ ≤ Real.exp (-N) := by
  have hO := ((hL7 S.towerSnocDense hTz c hc).2 S.towerSnocDense.numBlocks le_rfl).1 H
  have h1 := hO.2
  rw [norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF (neg_mem hN), neg_neg] at h1
  calc ‖h‖ = Real.exp (-N) * (Real.exp N * ‖h‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-N) * 1 := by gcongr
    _ = Real.exp (-N) := mul_one _

theorem norm_sub_le_max_ultrametric (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (by rw [norm_neg])

theorem real_exp_neg_lt_one_of_pos {x : ℝ} (h : 0 < x) : Real.exp (-x) < 1 := by
  have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
  rwa [Real.exp_zero] at this

theorem norm_add_lt_one_of_lt_one {a b : Ω} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem norm_sub_lt_one_of_lt_one {a b : Ω} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 :=
  (norm_sub_le_max_ultrametric a b).trans_lt (max_lt ha hb)

theorem norm_add_le_one_of_le_one {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_le_one_of_le_one {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 :=
  (norm_sub_le_max_ultrametric a b).trans (max_le ha hb)

end Gen

section Main

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ]

theorem phi_scaledFrameAnchor_nonneg (TS : Statement.TerminalSettingData S Ξ) (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : 0 ≤ derivationOrder (TS.frame.scaledFrameAnchor S.frame j) := by
  classical
  obtain ⟨hunit, hiff⟩ := hT.isTerminalFrame.scaledFrameMatrix_isLatticeBasis
  have hrow : MemRowLattice (TS.frame.scaledFrameMatrix S.frame) (TS.frame.scaledFrameMatrix S.frame j) := by
    intro l
    have e : (Matrix.vecMul (TS.frame.scaledFrameMatrix S.frame j) (TS.frame.scaledFrameMatrix S.frame)⁻¹) l = (TS.frame.scaledFrameMatrix S.frame * (TS.frame.scaledFrameMatrix S.frame)⁻¹) j l := by
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [e, Matrix.mul_nonsing_inv _ hunit, Matrix.one_apply]
    split_ifs <;> simp
  have htau := (hiff _).2 hrow
  have hne : TS.frame.scaledFrameMatrix S.frame j ≠ 0 := by
    intro h0
    exact hunit.ne_zero (Matrix.det_eq_zero_of_row_eq_zero j fun l => by rw [h0]; rfl)
  exact le_trans htau (hT.isTerminalData.tauSeminorm_le_anchorOrder _ hne)

theorem norm_scaledFrameAnchor_xpow_div_xpow_le_one (TS : Statement.TerminalSettingData S Ξ) (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) {g : ℝ} (hg : g ∈ divisibleValueGroup S.residueField)
    (hF : S.frame.IsMonomialFrame) : ‖TS.frame.scaledFrameAnchor S.frame j (S.frame.valuePow g) / S.frame.valuePow g‖ ≤ 1 := by
  rw [norm_div]
  exact div_le_one_of_le₀ (norm_derivation_apply_le_of_phi_nonneg _ (phi_scaledFrameAnchor_nonneg TS hT j) _) (norm_nonneg _)

theorem integral_before_thickData_of_deltaT_bounded (hDjT : Statement.FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) : Statement.DenseBlockIntegral (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hT M C zd hM hCB hzC hrho hzd haKh hFF hm2 hm3 Cev hCevG hCev2 hev j i q
  classical
  have hc2 : 0 < S.denseBlockLength := i.pos
  obtain ⟨hDj, hbdd⟩ := hDjT S Ξ TS hT j
  have hfree : IsStandardDenseData (TS.denseBlockData j) := ⟨hT.denseBlock_derivationFree.std, hT.denseBlock_derivationFree.maxThick, hT.denseBlock_derivationFree.tower_mem, hT.denseBlock_derivationFree.z_mem,
    hT.denseBlock_derivationFree.z_indep, hT.denseBlock_derivationFree.z_span, hT.denseBlock_derivationFree.Rf_isChart⟩
  have hF : S.frame.IsMonomialFrame := hfree.std.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLF2, -, hL7, -, -, -, hOC, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hB, -⟩ := allStatements_of_std S.residueField S.frame hfree.std
  set Sj := TS.denseBlockData j with hSj
  have hL1 : Sj.IsInfiniteBreadthBlock := Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame Sj hfree hc2
  have hTz : Sj.towerSnocDense.IsBlockTower S.frame := (Sj.tower.isTower_snoc_iff Sj.denseBlock S.frame).2 ⟨hfree.maxThick.1, hL1.1⟩
  have hC0 : 0 ≤ C := (hCB j).2.1
  have hCG : C ∈ divisibleValueGroup S.residueField := (hCB j).1
  haveI : Nonempty (Fin S.denseBlockLength) := ⟨i⟩
  set lam := TS.adaptedExponent₁ with hlamdef
  have hlamG : ∀ l, lam l ∈ divisibleValueGroup S.residueField := hT.adaptedExponent₁_mem_divisibleValueGroup
  have hle : ∀ l, lam l ≤ Statement.exponentMax lam := fun l => le_ciSup (Set.finite_range _).bddAbove l
  obtain ⟨i0, hi0⟩ : ∃ i0, lam i0 = Statement.exponentMax lam := exists_eq_ciSup_of_finite
  have hsp : ∀ a b, |lam a - lam b| ≤ Statement.exponentSpread lam := fun a b =>
    (le_ciSup (Set.finite_range _).bddAbove b).trans
      (le_ciSup (f := fun a => ⨆ b, |lam a - lam b|) (Set.finite_range _).bddAbove a)
  obtain ⟨a0, ha0⟩ : ∃ a0, (⨆ b, |lam a0 - lam b|) = Statement.exponentSpread lam := exists_eq_ciSup_of_finite
  obtain ⟨b0, hb0⟩ : ∃ b0, |lam a0 - lam b0| = ⨆ b, |lam a0 - lam b| := exists_eq_ciSup_of_finite
  have hspG : Statement.exponentSpread lam ∈ divisibleValueGroup S.residueField := by
    rw [← ha0, ← hb0]; exact Curves.Local.NormalModule.abs_mem_divisibleValueGroup (sub_mem (hlamG a0) (hlamG b0))
  have hsp0 : 0 ≤ Statement.exponentSpread lam := (abs_nonneg _).trans (hsp i0 i0)
  have hlmG : Statement.exponentMax lam ∈ divisibleValueGroup S.residueField := by rw [← hi0]; exact hlamG i0
  have hrho_pos : ∀ l, 0 < zd.radius l := fun l => by rw [hrho l]; linarith [hle l]
  let U0 : Finset Ω := Finset.univ.image (fun l => S.frame.valuePow Cev * Sj.derivationOfDenseDifference zd l) ∪
    Finset.univ.image (fun p : Fin S.denseBlockLength × Fin S.denseBlockLength => S.frame.valuePow Cev * Sj.approxConnectionEntry zd p.1 p.2)
  have hgU : ∀ l, S.frame.valuePow Cev * Sj.derivationOfDenseDifference zd l ∈ U0 := fun l =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)
  have hBaU : ∀ a b, S.frame.valuePow Cev * Sj.approxConnectionEntry zd a b ∈ U0 := fun a b =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩)
  have hU0 : (↑U0 : Set Ω) ⊆ Sj.denseHenselAlgebra zd := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨l, -, rfl⟩ | ⟨⟨a, b⟩, -, rfl⟩
    · exact (hev j l).1
    · exact (hev j a).2 b
  let eX : Finset ℝ := {Cev, M, Statement.exponentMax lam, Statement.exponentSpread lam, C}
  have heX : ∀ e ∈ eX, e ∈ divisibleValueGroup S.residueField := by
    intro e he
    simp only [eX, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
  let epX : Finset ℝ := (Finset.univ.image (fun p : Fin S.denseBlockLength × Fin S.denseBlockLength => lam p.1 - lam p.2 + Statement.exponentSpread lam)).filter
    (fun e => 0 < e)
  have hepX : ∀ e ∈ epX, e ∈ divisibleValueGroup S.residueField ∧ 0 < e := by
    intro e he
    simp only [epX, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨⟨⟨a, b⟩, rfl⟩, hpos⟩ := he
    exact ⟨add_mem (sub_mem (hlamG a) (hlamG b)) hspG, hpos⟩
  obtain ⟨c, hadm, -, hU, hE, hEp⟩ := exists_admissible_chart_of_dFree Sj hfree hc2 hL1 hOC hLF2 hL7 (hCB j) hzC hzd hrho_pos
    (hFF j) U0 hU0 eX heX epX hepX
  have hCevL : Cev ∈ c.lattice := hE _ (by simp [eX])
  have hML : M ∈ c.lattice := hE _ (by simp [eX])
  have hlmL : Statement.exponentMax lam ∈ c.lattice := hE _ (by simp [eX])
  have hspL : Statement.exponentSpread lam ∈ c.lattice := hE _ (by simp [eX])
  have hCL : C ∈ c.lattice := hE _ (by simp [eX])
  have hrestr := ((TowerChart.isChart_snoc_iff c).1 hadm.isChart).1
  have hσL : Sj.thickExponentDefect c ∈ c.lattice := by
    unfold DenseBlockData.thickExponentDefect
    exact AddSubgroup.sum_mem _ fun p _ =>
      AddSubgroup.sub_mem _ (hrestr.radius_mem_lattice p) (hadm.flatChart_lat_le (hfree.Rf_isChart.radius_mem_lattice p))
  have hσG : Sj.thickExponentDefect c ∈ divisibleValueGroup S.residueField := chart_mem_divisibleValueGroup_of_mem_lat c hadm.isChart.isBaseChart hσL
  obtain ⟨⟨hσ0, hση, -, -⟩, -, -⟩ := Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart S.residueField S.frame Sj hfree hL1 C C zd c (hCB j) (Or.inr rfl) hadm
  have hgG : ∀ p, TS.towerShift p ∈ divisibleValueGroup S.residueField := fun p => by
    have hcl : AddSubmonoid.closure (Set.range TS.frame.frameExponent) ≤ (divisibleValueGroup S.residueField).toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (by rintro _ ⟨l, rfl⟩; exact hT.isTerminalFrame.frameExponent_mem_divisibleValueGroup l)
    exact hcl (hT.terminalTower_spec.2.2.1 p).1
  have hetaF : Sj.flatChart.totalGap < ((1 : ℝ) : EReal) := by
    show (Statement.rescaledChart TS.baseChart TS.towerShift).totalGap < _
    rw [rescaledChart_eta hfree.std TS.tower TS.baseChart TS.towerShift hgG]
    exact hT.baseChart_spec.2.1.trans_le (EReal.coe_le_coe_iff.2 (min_le_right _ _))
  have hηbot : Sj.flatChart.totalGap ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hση
  have hηtop : Sj.flatChart.totalGap ≠ ⊤ := ne_top_of_lt hetaF
  set et := Sj.flatChart.totalGap.toReal with het
  have hηe : Sj.flatChart.totalGap = ((et : ℝ) : EReal) := (EReal.coe_toReal hηtop hηbot).symm
  have het1 : et < 1 := by have := hetaF; rw [hηe] at this; exact_mod_cast this
  have hσe : Sj.thickExponentDefect c ≤ et := by have := hση; rw [hηe] at this; exact_mod_cast this
  set σ := Sj.thickExponentDefect c with hσdef
  have hNL : M - Statement.exponentMax lam - Statement.exponentSpread lam - 2 * C - σ ∈ c.lattice :=
    sub_mem (sub_mem (sub_mem (sub_mem hML hlmL) hspL) (by
      have : 2 * C = C + C := by ring
      rw [this]; exact add_mem hCL hCL)) hσL
  have hreq : ∀ a b : Fin Sj.trdeg, S.frame.valuePow (lam a - lam b + Statement.exponentSpread lam) ∈ c.stageRing 0 := by
    intro a b
    have hnn : 0 ≤ lam a - lam b + Statement.exponentSpread lam := by
      have := neg_abs_le (lam a - lam b); linarith [hsp a b]
    rcases hnn.lt_or_eq with hpos | h0
    · exact (hEp _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩, hpos⟩)).1
    · rw [← h0, Curves.Local.Derivations.xpow_zero hF]; exact one_mem _
  have hgen := Foliation.AllRanks.Local.DenseDecomposition.denseCoordinateDerivativeExpansionForAllData S.residueField S.frame Sj hfree hL1 C (M - Statement.exponentMax lam - Statement.exponentSpread lam - 2 * C - σ) zd c
  obtain ⟨hmin, -, -, hmain⟩ := Foliation.AllRanks.Local.DenseDecomposition.minDenseExponent_eq_and_denseCoordinateDerivativeExpansion_of_radius_eq_sub Sj hc2 C M (Statement.exponentMax lam) (Statement.exponentSpread lam) lam zd c hrho hle
    ⟨i0, hi0⟩ hgen (hCB j) C (Or.inr rfl) hadm hNL hreq
  have hCev0 : 0 ≤ Cev := by linarith
  have hgR : ∀ l, S.frame.valuePow Cev * Sj.derivationOfDenseDifference zd l ∈ c.stageRing Sj.towerSnocDense.numBlocks := fun l => hU (Finset.mem_coe.2 (hgU l))
  have hBaR : ∀ a b, S.frame.valuePow Cev * Sj.approxConnectionEntry zd a b ∈ c.stageRing Sj.towerSnocDense.numBlocks := fun a b => hU (Finset.mem_coe.2 (hBaU a b))
  obtain ⟨-, hDz⟩ := hmain Cev hCevL hCev0 hgR hBaR
  obtain ⟨-, hL13b, -, hL13d⟩ := Foliation.AllRanks.Local.DenseDecomposition.normalMatrixApproximation S.residueField S.frame Sj hfree hL1 C C zd c (hCB j) (Or.inr rfl) hadm
  obtain ⟨hDh, hBl⟩ := scaledFrameAnchor_eq_and_B_eq_nablaMatrix TS hT j hDj hbdd
  have hρmG : M - Statement.exponentMax lam ∈ divisibleValueGroup S.residueField := sub_mem hM hlmG
  have h2CG : 2 * C ∈ divisibleValueGroup S.residueField := by
    have : 2 * C = C + C := by ring
    rw [this]; exact add_mem hCG hCG

  have key : ∀ a b : Fin S.denseBlockLength,
      ‖Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev a b + (if a = b then TS.frame.logDerivOfMonomial S.frame j (lam a) else 0) - TS.adaptedConnMatrix₁ j a b‖ < 1 ∧
      ‖Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev a b‖ ≤ 1 := by
    intro a b
    have hB1 := hL13b a b
    have hB2 := hL13d Cev hCevL hCev0 hBaR a b
    rw [hmin] at hB1 hB2
    rw [hηe, ← EReal.coe_sub, ← EReal.coe_sub] at hB1
    have hn1 := (coe_le_nu_iff' _ _).1 hB1
    have hn2 := norm_le_exp_neg_of_inXPowMulChart Sj hF hL7 hTz hadm.isChart (sub_mem (sub_mem hρmG h2CG) hσG) hB2
    have hY : ‖Sj.denseEval zd Cev (Sj.approxConnectionEntry zd a b) - Sj.connectionEntry a b‖ ≤ Real.exp (-(M - Statement.exponentMax lam - 2 * C - et)) := by
      have e : Sj.denseEval zd Cev (Sj.approxConnectionEntry zd a b) - Sj.connectionEntry a b =
          (Sj.approxConnectionEntry zd a b - Sj.connectionEntry a b) - (Sj.approxConnectionEntry zd a b - Sj.denseEval zd Cev (Sj.approxConnectionEntry zd a b)) := by ring
      rw [e]
      refine (norm_sub_le_max_ultrametric _ _).trans (max_le ?_ ?_)
      · exact hn1.trans (Real.exp_le_exp.2 (by linarith))
      · exact hn2.trans (Real.exp_le_exp.2 (by linarith))
    have hHv : Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev a b = S.frame.valuePow (lam a - lam b) * Sj.denseEval zd Cev (Sj.approxConnectionEntry zd a b) := by
      have e : zd.radius b - zd.radius a = lam a - lam b := by rw [hrho, hrho]; ring
      unfold Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry
      rw [e]
    have hH1 := gauge_monomialDiagonal_apply (q := S.denseBlockLength) hF (TS.frame.scaledFrameAnchor S.frame j) (TS.toCoordData.module₁.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j)) lam hlamG a b
    have hX : Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev a b + (if a = b then TS.frame.logDerivOfMonomial S.frame j (lam a) else 0) - TS.adaptedConnMatrix₁ j a b =
        S.frame.valuePow (lam a - lam b) * (Sj.denseEval zd Cev (Sj.approxConnectionEntry zd a b) - Sj.connectionEntry a b) := by
      have hH1' : TS.adaptedConnMatrix₁ j a b = S.frame.valuePow (lam a - lam b) * TS.toCoordData.module₁.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) a b +
          (if a = b then TS.frame.scaledFrameAnchor S.frame j (S.frame.valuePow (lam a)) / S.frame.valuePow (lam a) else 0) := hH1
      have hel : TS.frame.logDerivOfMonomial S.frame j (lam a) = TS.frame.scaledFrameAnchor S.frame j (S.frame.valuePow (lam a)) / S.frame.valuePow (lam a) := rfl
      rw [hel]
      linear_combination hHv - hH1' + S.frame.valuePow (lam a - lam b) * hBl a b
    have hXn : ‖Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev a b + (if a = b then TS.frame.logDerivOfMonomial S.frame j (lam a) else 0) - TS.adaptedConnMatrix₁ j a b‖ < 1 := by
      rw [hX, norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF (sub_mem (hlamG a) (hlamG b))]
      calc Real.exp (-(lam a - lam b)) * ‖Sj.denseEval zd Cev (Sj.approxConnectionEntry zd a b) - Sj.connectionEntry a b‖
          ≤ Real.exp (-(lam a - lam b)) * Real.exp (-(M - Statement.exponentMax lam - 2 * C - et)) := by gcongr
        _ = Real.exp (-(lam a - lam b + (M - Statement.exponentMax lam - 2 * C - et))) := by
            rw [← Real.exp_add]; ring_nf
        _ < 1 := by
            apply real_exp_neg_lt_one_of_pos
            have := neg_abs_le (lam a - lam b)
            linarith [hsp a b]
    refine ⟨hXn, ?_⟩
    have hite : ‖(if a = b then TS.frame.logDerivOfMonomial S.frame j (lam a) else 0)‖ ≤ 1 := by
      split_ifs
      · exact norm_scaledFrameAnchor_xpow_div_xpow_le_one TS hT j (hlamG a) hF
      · simp
    have e : Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev a b = (Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev a b + (if a = b then TS.frame.logDerivOfMonomial S.frame j (lam a) else 0) -
        TS.adaptedConnMatrix₁ j a b) - (if a = b then TS.frame.logDerivOfMonomial S.frame j (lam a) else 0) + TS.adaptedConnMatrix₁ j a b := by ring
    rw [e]
    exact norm_add_le_one_of_le_one (norm_sub_le_one_of_le_one hXn.le hite) (hT.adaptedConnMatrix₁_integral j a b)
  refine ⟨(key i q).1, (key i q).2, Or.inr ?_⟩

  have hR := hDz i
  have hNG : M - Statement.exponentMax lam - Statement.exponentSpread lam - 2 * C - σ ∈ divisibleValueGroup S.residueField :=
    sub_mem (sub_mem (sub_mem hρmG hspG) h2CG) hσG
  have hRn := norm_le_exp_neg_of_inXPowMulChart Sj hF hL7 hTz hadm.isChart hNG hR
  have hRlt : ‖Sj.derivationFn (Sj.denseCoordinate zd i) - (Sj.normalizedEvalDerivative zd Cev i + ∑ q', Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev i q' * Sj.denseCoordinate zd q' -
      Sj.logDerivativeOfMonomial zd i * Sj.denseCoordinate zd i)‖ < 1 :=
    hRn.trans_lt (real_exp_neg_lt_one_of_pos (by linarith))
  have hLJ := towerTopField_le_Ka_of_dfree_basic Sj hfree hB
  have hxKa : ∀ g ∈ divisibleValueGroup S.residueField, S.frame.valuePow g ∈ algClosureInCompletion S.residueField := fun g hg =>
    hLJ (frameFieldAlgClosure_le_towerTopField_of_dfree Sj hfree hB (xpow_mem_frameFieldAlgClosure hF hg))
  have hzeta : ∀ l, ‖Sj.denseCoordinate zd l‖ < 1 ∧ Sj.denseCoordinate zd l ∈ algClosureInCompletion S.residueField := by
    intro l
    have hρG : zd.radius l ∈ divisibleValueGroup S.residueField := (hzd l).2.1
    refine ⟨?_, ?_⟩
    · show ‖(S.denseBlock l - zd.center l) / S.frame.valuePow (zd.radius l)‖ < 1
      rw [norm_div, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF hρG, div_lt_one (Real.exp_pos _)]
      exact (coe_lt_nu_iff' _ _).1 (hzd l).2.2
    · show (S.denseBlock l - zd.center l) / S.frame.valuePow (zd.radius l) ∈ algClosureInCompletion S.residueField
      exact div_mem (sub_mem (K_le_Ka _ (hfree.z_mem l)) (hLJ (hzd l).1)) (hxKa _ hρG)
  have hDf : ∀ h ∈ algClosureInCompletion S.residueField, Sj.derivationFn h = TS.frame.scaledFrameAnchor S.frame j h := fun h hh => by
    have e : Sj.derivationFn h = ((TS.residueFrameDeriv j ⟨h, hh⟩ : algClosureInCompletion S.residueField) : Ω) := derivationToFun_coe_Ka (TS.residueFrameDeriv j) ⟨h, hh⟩
    rw [e, hDj]
  have hφ := phi_scaledFrameAnchor_nonneg TS hT j
  have h1 : ‖Sj.derivationFn (Sj.denseCoordinate zd i)‖ < 1 := by
    rw [hDf _ (hzeta i).2]
    exact (norm_derivation_apply_le_of_phi_nonneg _ hφ _).trans_lt (hzeta i).1
  have h2 : ‖Sj.logDerivativeOfMonomial zd i * Sj.denseCoordinate zd i‖ < 1 := by
    rw [norm_mul]
    have hel : ‖Sj.logDerivativeOfMonomial zd i‖ ≤ 1 := by
      show ‖Sj.derivationFn (S.frame.valuePow (zd.radius i)) / S.frame.valuePow (zd.radius i)‖ ≤ 1
      rw [hDf _ (hxKa _ (hzd i).2.1)]
      exact norm_scaledFrameAnchor_xpow_div_xpow_le_one TS hT j (hzd i).2.1 hF
    calc ‖Sj.logDerivativeOfMonomial zd i‖ * ‖Sj.denseCoordinate zd i‖ ≤ 1 * ‖Sj.denseCoordinate zd i‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact (hzeta i).1
  have h3 : ‖∑ q', Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev i q' * Sj.denseCoordinate zd q'‖ < 1 := by
    rw [← zero_lt_nu_iff]
    have := lt_nu_sum' Finset.univ (fun q' => Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev i q' * Sj.denseCoordinate zd q') 0 (fun q' _ => by
      rw [EReal.coe_zero, zero_lt_nu_iff, norm_mul]
      calc ‖Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev i q'‖ * ‖Sj.denseCoordinate zd q'‖ ≤ 1 * ‖Sj.denseCoordinate zd q'‖ := by gcongr; exact (key i q').2
        _ < 1 := by rw [one_mul]; exact (hzeta q').1)
    rwa [EReal.coe_zero] at this
  have e : Sj.normalizedEvalDerivative zd Cev i = Sj.derivationFn (Sj.denseCoordinate zd i) - ∑ q', Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev i q' * Sj.denseCoordinate zd q' +
      Sj.logDerivativeOfMonomial zd i * Sj.denseCoordinate zd i - (Sj.derivationFn (Sj.denseCoordinate zd i) - (Sj.normalizedEvalDerivative zd Cev i +
        ∑ q', Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry Sj zd Cev i q' * Sj.denseCoordinate zd q' - Sj.logDerivativeOfMonomial zd i * Sj.denseCoordinate zd i)) := by ring
  rw [e]
  exact norm_sub_lt_one_of_lt_one (norm_add_lt_one_of_lt_one (norm_sub_lt_one_of_lt_one h1 h3) h2) hRlt

end Main

end Foliation.AllRanks.Local.TerminalCase
