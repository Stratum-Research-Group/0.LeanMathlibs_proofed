import Foliation.AllRanks.Local.TerminalCase.ChartTransportAndRules
import Foliation.AllRanks.Local.TowerCharts.TowerChartKapEnlargement
import Foliation.AllRanks.Local.TowerCharts.TowerChartDnLeadCoeff
import Foliation.AllRanks.Local.RuleLists.ChartRulesMet

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Foliation.Statement GoodLocus Statement Curves.LocalToGlobal StrictHenselianSetting RuleLists GradedData TowerCharts Splitting
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem lam2abs_nonneg {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) : 0 ≤ TS.adaptedExponent₂AbsMax :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem abs_le_lam2abs {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) (l) :
    |TS.adaptedExponent₂ l| ≤ TS.adaptedExponent₂AbsMax := le_ciSup (f := fun l => |TS.adaptedExponent₂ l|) (Set.finite_range _).bddAbove l

theorem isChartExponent_of_mem_lat {S : StrictHenselianSetting k Ω E} (hF : S.frame.IsMonomialFrame) (c : TowerChart S.frame S.extendedTower) {e : ℝ} (h0 : 0 ≤ e) (hL : e ∈ c.lattice)
    (hR : 0 < e → S.frame.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) : IsChartExponent S c e := by
  refine ⟨hL, ?_⟩
  rcases h0.lt_or_eq with hp | h0
  · exact (hR hp).1
  · rw [← h0, Curves.Local.Derivations.xpow_zero hF]; exact one_mem _

theorem le_exponentMax {q : ℕ} (lam : Fin q → ℝ) (i : Fin q) : lam i ≤ exponentMax lam :=
  le_ciSup (Set.finite_range _).bddAbove i

theorem exponentSpread_ge_abs_sub {q : ℕ} (lam : Fin q → ℝ) (a b : Fin q) : |lam a - lam b| ≤ exponentSpread lam :=
  (le_ciSup (Set.finite_range _).bddAbove b).trans
    (le_ciSup (f := fun a => ⨆ b, |lam a - lam b|) (Set.finite_range _).bddAbove a)

theorem exponentMax_mem_divisibleValueGroup {K : IntermediateField k Ω} {q : ℕ} (hq : 0 < q) (lam : Fin q → ℝ) (h : ∀ i, lam i ∈ divisibleValueGroup K) :
    exponentMax lam ∈ divisibleValueGroup K := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, lam i0 = exponentMax lam := exists_eq_ciSup_of_finite
  rw [← hi0]; exact h i0

theorem exponentSpread_mem_divisibleValueGroup {K : IntermediateField k Ω} {q : ℕ} (hq : 0 < q) (lam : Fin q → ℝ) (h : ∀ i, lam i ∈ divisibleValueGroup K) :
    exponentSpread lam ∈ divisibleValueGroup K := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, (⨆ b, |lam a0 - lam b|) = exponentSpread lam := exists_eq_ciSup_of_finite
  obtain ⟨b0, hb0⟩ : ∃ b0, |lam a0 - lam b0| = ⨆ b, |lam a0 - lam b| := exists_eq_ciSup_of_finite
  rw [← ha0, ← hb0]; exact Curves.Local.NormalModule.abs_mem_divisibleValueGroup (sub_mem (h a0) (h b0))

theorem addValReal_pos_of_norm_lt_one {a : Ω} (h0 : a ≠ 0) (h1 : ‖a‖ < 1) : 0 < addValReal a := by
  unfold addValReal
  have := Real.log_neg (norm_pos_iff.2 h0) h1
  linarith

theorem norm_eq_exp_neg_addValReal {a : Ω} (h0 : a ≠ 0) : ‖a‖ = Real.exp (-addValReal a) := by
  unfold addValReal; rw [neg_neg, Real.exp_log (norm_pos_iff.2 h0)]

theorem Mv_bounds {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) (hTS : TS.IsTerminalSettingData)
    {M' a : ℝ} (hM'G : M' ∈ divisibleValueGroup S.residueField) (h1 : a + TS.adaptedExponent₂AbsMax ≤ M') (h0 : 0 ≤ M') (i : Fin S.dim) :
    TS.chartExponents M' i ∈ divisibleValueGroup S.residueField ∧ a ≤ TS.chartExponents M' i := by
  have hl := lam2abs_nonneg TS
  unfold TerminalSettingData.chartExponents
  split_ifs with hi
  · refine ⟨by rw [two_mul]; exact add_mem hM'G hM'G, by linarith⟩
  · refine ⟨sub_mem hM'G (hTS.adaptedExponent₂_mem_divisibleValueGroup _), ?_⟩
    have := (le_abs_self _).trans (abs_le_lam2abs TS ⟨(i : ℕ) - S.numRoots, by have := i.isLt; omega⟩)
    linarith

theorem CT_mem_divisibleValueGroup {S : StrictHenselianSetting k Ω E} {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := by
  unfold centreBound
  have hf : ∀ p : S.extendedTower.Index, (c.dataPairs p).2 + Cq (c.dataPairs p).1 ∈ divisibleValueGroup S.residueField := fun p =>
    add_mem (hc.isBlockData p.1 p.2).2.1 (hCq _).1
  rcases isEmpty_or_nonempty S.extendedTower.Index with hE | hE
  · rw [Real.iSup_of_isEmpty, max_self]; exact zero_mem _
  · obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : S.extendedTower.Index => (c.dataPairs p).2 + Cq (c.dataPairs p).1)
    rw [← hp]
    rcases le_total 0 ((c.dataPairs p).2 + Cq (c.dataPairs p).1) with h | h
    · rw [max_eq_right h]; exact hf p
    · rw [max_eq_left h]; exact zero_mem _

theorem half_mem_divisibleValueGroup {K : IntermediateField k Ω} {x : ℝ} (h : x ∈ divisibleValueGroup K) : x / 2 ∈ divisibleValueGroup K := by
  have := Submodule.smul_mem (divisibleValueGroup K) ((2 : ℚ)⁻¹) h
  convert this using 1
  rw [Rat.smul_def]; push_cast; ring

theorem xpow_neg_addValReal_mul_mem_normLeOneIn_and_inv {K : IntermediateField k Ω} {F : MonomialFrame K} (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F)
    {L : IntermediateField k Ω} (hxL : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ L) {G : Ω} (hG : G ∈ L) (h0 : G ≠ 0) :
    F.valuePow (-addValReal G) * G ∈ normLeOneIn L ∧ F.valuePow (addValReal G) * G⁻¹ ∈ normLeOneIn L := by
  have hv : addValReal G ∈ divisibleValueGroup K := hD1.1 G h0
  have hn := norm_eq_exp_neg_addValReal h0
  refine ⟨⟨mul_mem (hxL _ (neg_mem hv)) hG, ?_⟩, ⟨mul_mem (hxL _ hv) (inv_mem hG), ?_⟩⟩
  · rw [norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF (neg_mem hv), hn, ← Real.exp_add]; simp
  · rw [norm_mul, norm_inv, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF hv, hn, ← Real.exp_neg, ← Real.exp_add]; simp

theorem half_le_Mv {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) {M' : ℝ}
    (h0 : 0 ≤ M') (h1 : TS.adaptedExponent₂AbsMax ≤ M' / 2) (i : Fin S.dim) : 0 ≤ TS.chartExponents M' i - M' / 2 := by
  unfold TerminalSettingData.chartExponents
  split_ifs with hi
  · linarith
  · have := (le_abs_self _).trans (abs_le_lam2abs TS ⟨(i : ℕ) - S.numRoots, by have := i.isLt; omega⟩)
    linarith

theorem terminalChartExists_of_nonempty_block (hD8b : SaturatingElementExists (k := k) (Ω := Ω) (E := E)) (hD8c : FrameDerivExpansion (k := k) (Ω := Ω) (E := E))
    (hL5 : FrameBracketIntegral (k := k) (Ω := Ω) (E := E)) (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E))
    (hList : ExistsScaledList (k := k) (Ω := Ω) (E := E)) (hIntel : TerminalIntegralElementsMemIntegers (k := k) (Ω := Ω) (E := E))
    (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ) (hTS : TS.IsTerminalSettingData)
    (D : RationalCharts.UniformizationData k Ω E) (hComp : SameTowerData S D) (hConv : D.StandingConventions)
    (hMon : ∀ a ∈ D.monomials, a ∉ D.supportPrime) (hPos : ∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) (hDiv : ∀ a ∈ D.divisorEquations, a ∈ D.supportPrime)
    (hc2 : 0 < S.denseBlockLength) :
    ∃ CS : TerminalChartData TS, CS.IsTerminalChart ∧ ListsMatch S D CS.ruleList := by
  classical
  have hSG := hTS.isStdG
  have hS := hSG.toIsStandardRings
  have hstd : IsStandardFramedSetup S.residueField S.frame := hS.frame_standard
  have hF : S.frame.IsMonomialFrame := hstd.2
  have hfree0 : IsStandardDenseData TS.denseBlockDataNoDeriv := hTS.denseBlock_derivationFree
  have hfreej : ∀ j, IsStandardDenseData (TS.denseBlockData j) := fun j => ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem,
    hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep, hTS.denseBlock_derivationFree.z_span, hTS.denseBlock_derivationFree.Rf_isChart⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, hC1L1, -, -, hL4p, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -⟩ := allStatements_of_std S.residueField S.frame hstd
  have hL1 : TS.denseBlockDataNoDeriv.IsInfiniteBreadthBlock := Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame TS.denseBlockDataNoDeriv hfree0 hc2
  have hL1j : ∀ j, (TS.denseBlockData j).IsInfiniteBreadthBlock := fun j => Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame (TS.denseBlockData j) (hfreej j) hc2
  set T1 : BlockTower Ω := rescaledTower S.frame TS.tower TS.towerShift with hT1
  set T2 : BlockTower Ω := T1.snoc S.denseBlock with hT2
  have hTw : S.extendedTower = T2 := by rw [hT2, hT1, ← hTS.tower_eq_rescaled]; exact hS.extendedTower_spec.2.2.2.2.1 hc2
  have hJ' : S.extendedTower.numBlocks = TS.tower.numBlocks + 1 := by rw [hTw]; rfl
  have hKa : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

  obtain ⟨g, hg⟩ := hD8b S Ξ TS hTS
  choose fpc aij Bco eli elll hexp using fun j => hD8c S Ξ TS hTS j
  obtain ⟨cst, hcst⟩ := hL5 S Ξ TS hTS

  obtain ⟨C0, -, hC0⟩ := exists_nu_lower_bound ((Finset.univ.biUnion fun j => (TS.denseBlockData j).scaledCoeffDerivativeSet 0) ∪
    Finset.univ.image S.denseBlock)
  have hC0FF : ∀ j, ∀ h ∈ (TS.denseBlockData j).coeffDerivativeSet, ((-C0 : ℝ) : EReal) ≤ addVal h := by
    intro j h hh
    have := hC0 (S.frame.valuePow 0 * h) (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      (TS.denseBlockData j).xpow_mul_mem_scaledCoeffDerivativeSet hh⟩))
    rwa [Curves.Local.Derivations.xpow_zero hF, one_mul] at this
  have hC0z : ∀ i, ((-C0 : ℝ) : EReal) ≤ addVal (S.denseBlock i) := fun i =>
    hC0 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))

  obtain ⟨L, hL, hDnLC, hLink, hgM, hC0L, hfpc, haij, heli, helll, hcstL⟩ := hList S Ξ TS hTS D hComp hConv
    hMon hPos hDiv g hg fpc aij Bco eli elll (fun j => (hexp j).1) cst (fun i j => (hcst i j).1)
    (fun i j l => (hcst i j).2.1 l) C0
  set C := L.scaleConstant with hCdef
  have hCG : C ∈ divisibleValueGroup S.residueField := hL.scaleConstant_spec.1
  have hC0' : 0 ≤ C := hL.scaleConstant_spec.2.1
  have hle0 : ((-C : ℝ) : EReal) ≤ ((-C0 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
  have hCB : ∀ j, (TS.denseBlockData j).IsCoeffBound C := fun j => ⟨hCG, hC0', fun h hh => hle0.trans (hC0FF j h hh)⟩
  have hzC : ∀ i, ((-C : ℝ) : EReal) ≤ addVal (S.denseBlock i) := fun i => hle0.trans (hC0z i)

  set Cq := conjugatePoleSum S with hCqdef
  have hCq : S.IsCentreBoundAdmissible Cq := isCentreBoundAdmissible_conjugatePoleSum hS
  obtain ⟨Qup, hQup, hQ0f⟩ := exists_rules_forcing_meetsTowerChartRules S hSG L hL Cq hCq

  let d0 : S.extendedTower.Index → Ω × ℝ := fun _ => (0, 0)
  have hint := fun j => hIntel S Ξ TS hTS (fun j => (hDjT S Ξ TS hTS j).1) j
  set intelS : Finset Ω := Finset.univ.biUnion fun j : Fin TS.ρ =>
    (Finset.univ.image fun l => TS.toCoordData.boundaryLogCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) l) ∪
    (Finset.univ.image fun q => TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) q) ∪
    (Finset.univ.image fun i => TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i) ∪
    (Finset.univ.image fun p : Fin (S.dim - S.numRoots) × Fin (S.dim - S.numRoots) => TS.adaptedConnMatrix₂ j p.1 p.2) with hintelS
  have hintelO : (↑intelS : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) := by
    intro x hx
    simp only [Finset.mem_coe, hintelS, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    obtain ⟨j, ((⟨l, rfl⟩ | ⟨q, rfl⟩) | ⟨i, rfl⟩) | ⟨⟨l, l'⟩, rfl⟩⟩ := hx
    · exact (hint j).1 l
    · exact (hint j).2.1 q
    · exact (hint j).2.2.1 i
    · exact (hint j).2.2.2 l l'
  set Top : Finset Ω := Qup.required S.extendedTower.numBlocks d0 ∪ intelS with hTopdef
  have hTopO : (↑Top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) := by
    rw [hTopdef, Finset.coe_union]
    refine Set.union_subset ?_ hintelO
    have := hQup.2.1 S.extendedTower.numBlocks d0
    rwa [hKa] at this

  set lam := TS.adaptedExponent₁ with hlamdef
  obtain ⟨M, zd, hM, hM1, hrho, hzd, haKh, hm1, hTopA⟩ := exists_zData_of_isTerminalSettingData TS hTS hc2 C hCB Top hTopO
    (max (TS.τ₀ + 1 + exponentMax lam + C + 1) (exponentMax lam + exponentSpread lam + 2 * C + 2))
  have hmx1 := le_max_left (TS.τ₀ + 1 + exponentMax lam + C + 1) (exponentMax lam + exponentSpread lam + 2 * C + 2)
  have hmx2 := le_max_right (TS.τ₀ + 1 + exponentMax lam + C + 1) (exponentMax lam + exponentSpread lam + 2 * C + 2)
  have hm2 : TS.τ₀ + 1 ≤ M - exponentMax lam - C - 1 := by linarith
  have hm3 : 0 < M - (exponentMax lam + exponentSpread lam + 2 * C + 1) := by linarith

  choose Nj hNj using fun j => exists_threshold_xpow_mul_mem_Az (TS.denseBlockData j) (hfreej j) hCG hC0' hzd (hm1 j)
  obtain ⟨Cev, hCevG, hCev1, -⟩ := CodimOne.CurvesInputs.exists_mem_divisibleValueGroup_ge_nonneg TS.denseBlockDataNoDeriv hfree0
    (max (2 * C + 1) (∑ j, |Nj j|))
  have hCev2 : 2 * C + 1 ≤ Cev := (le_max_left _ _).trans hCev1
  have hev : ∀ j i, S.frame.valuePow Cev * (TS.denseBlockData j).derivationOfDenseDifference zd i ∈ (TS.denseBlockData j).denseHenselAlgebra zd ∧
      ∀ q, S.frame.valuePow Cev * (TS.denseBlockData j).approxConnectionEntry zd i q ∈ (TS.denseBlockData j).denseHenselAlgebra zd := by
    intro j i
    refine hNj j Cev hCevG ?_ i
    have h1 : |Nj j| ≤ ∑ j, |Nj j| := Finset.single_le_sum (f := fun j => |Nj j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    linarith [le_abs_self (Nj j), le_max_right (2 * C + 1) (∑ j, |Nj j|)]
  have hL11 := integral_before_thickData_of_deltaT_bounded hDjT S Ξ TS hTS M C zd hM hCB hzC hrho hzd haKh hm1 hm2 hm3 Cev hCevG
    hCev2 hev

  have hevLJ : ∀ j {h : Ω}, S.frame.valuePow Cev * h ∈ (TS.denseBlockData j).denseHenselAlgebra zd → (TS.denseBlockData j).denseEval zd Cev h ∈ (TS.denseBlockData j).towerTopField := by
    intro j h hh
    have hevA := (hL4p (TS.denseBlockData j).towerTopField (isBaseField_towerTopField_of_dFree (TS.denseBlockData j) (hfreej j)) S.denseBlock (hL1j j).1 zd hzd).2.2.2.2.1.1
    exact mul_mem (CodimOne.CurvesInputs.xpow_mem_towerTopField (TS.denseBlockData j) (hfreej j) (neg_mem hCevG)) (hevA _ hh).1

  have hl2 := lam2abs_nonneg TS
  have hCT0 : ∀ d, 0 ≤ S.centreBound Cq d := fun d => le_max_left _ _
  choose Mp hMpG hMpb hMp0 using fun d : S.extendedTower.Index → Ω × ℝ => CodimOne.CurvesInputs.exists_mem_divisibleValueGroup_ge_nonneg TS.denseBlockDataNoDeriv hfree0
    (max (L.minScale + TS.adaptedExponent₂AbsMax) (max (2 * (3 * TS.adaptedExponent₂AbsMax + C + S.centreBound Cq d) + 1) (C + realValuation S L.positiveMonomial + TS.adaptedExponent₂AbsMax)))
  have hMpb1 : ∀ d, L.minScale + TS.adaptedExponent₂AbsMax ≤ Mp d := fun d => (le_max_left _ _).trans (hMpb d)
  have hMpb2 : ∀ d, 2 * (3 * TS.adaptedExponent₂AbsMax + C + S.centreBound Cq d) + 1 ≤ Mp d := fun d =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hMpb d)
  have hMpb3 : ∀ d, C + realValuation S L.positiveMonomial + TS.adaptedExponent₂AbsMax ≤ Mp d := fun d =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hMpb d)
  let Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ := fun d => TS.chartExponents (Mp d)
  have hMf : ∀ d i, Mf d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ Mf d i ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ Mf d i := fun d i =>
    ⟨(Mv_bounds TS hTS (hMpG d) (hMpb1 d) (hMp0 d) i).1, (Mv_bounds TS hTS (hMpG d) (hMpb1 d) (hMp0 d) i).2,
      (Mv_bounds TS hTS (hMpG d) (hMpb3 d) (hMp0 d) i).2⟩
  obtain ⟨Q0, hQ0, hQ0lev, hQ0m⟩ := hQ0f Mf hMf

  let G : Fin TS.ρ → Fin S.denseBlockLength → Ω := fun j i => (TS.denseBlockData j).normalizedEvalDerivative zd Cev i
  let Hv : Fin TS.ρ → Fin S.denseBlockLength → Fin S.denseBlockLength → Ω := fun j i q => Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry (TS.denseBlockData j) zd Cev i q
  let HvR : Fin TS.ρ → Fin S.denseBlockLength → Fin S.denseBlockLength → Ω := fun j i q => Hv j i q - residueInKappa S.frame (Hv j i q)
  let σf : (T2.Index → Ω × ℝ) → ℝ := fun d => ∑ p : T1.Index, ((d (T1.castSuccIdx S.denseBlock p)).2 - TS.rescaledBaseChart.radius p)
  let TopZ : Finset Ω := (Finset.univ.biUnion fun j => (TS.denseBlockData j).scaledCoeffDerivativeSet C) ∪ intelS
  let ReqJZ : Finset Ω := (Finset.univ.image fun i => S.frame.valuePow C * zd.center i) ∪
    (Finset.univ.image fun p => TS.rescaledBaseChart.normalizedCoord p) ∪
    (Finset.univ.image fun x : Fin TS.ρ × Fin S.denseBlockLength => S.frame.valuePow (-addValReal (G x.1 x.2)) * G x.1 x.2) ∪
    (Finset.univ.image fun x : Fin TS.ρ × Fin S.denseBlockLength => S.frame.valuePow (addValReal (G x.1 x.2)) * (G x.1 x.2)⁻¹) ∪
    (Finset.univ.image fun x : Fin TS.ρ × Fin S.denseBlockLength × Fin S.denseBlockLength =>
      S.frame.valuePow (-addValReal (HvR x.1 x.2.1 x.2.2)) * HvR x.1 x.2.1 x.2.2) ∪
    (Finset.univ.image fun x : Fin TS.ρ × Fin S.denseBlockLength × Fin S.denseBlockLength =>
      S.frame.valuePow (addValReal (HvR x.1 x.2.1 x.2.2)) * (HvR x.1 x.2.1 x.2.2)⁻¹)
  let Pz : (T2.Index → Ω × ℝ) → Finset ℝ := fun d => {C} ∪ (Finset.univ.image fun q => exponentMax lam - lam q) ∪
    (Finset.univ.image fun x : Fin S.denseBlockLength × Fin S.denseBlockLength => lam x.1 - lam x.2 + exponentSpread lam) ∪
    (Finset.univ.image fun x : Fin TS.ρ × Fin S.denseBlockLength => addValReal (G x.1 x.2)) ∪
    (Finset.univ.image fun x : Fin TS.ρ × Fin S.denseBlockLength × Fin S.denseBlockLength => addValReal (HvR x.1 x.2.1 x.2.2)) ∪
    (Finset.univ.image fun q => zd.radius q - TS.denseBlockDataNoDeriv.minDenseExponent zd) ∪
    {M - exponentMax lam - exponentSpread lam - 2 * C - σf d, M - exponentMax lam - C - σf d, Cev - 2 * C - σf d}
  let E0z : (T2.Index → Ω × ℝ) → Finset ℝ := fun d => Pz d ∪ {M, Cev, TS.denseBlockDataNoDeriv.minDenseExponent zd, exponentMax lam, exponentSpread lam} ∪
    (Finset.univ.image TS.frame.frameExponent) ∪ (Finset.univ.image lam) ∪ (Finset.univ.image TS.adaptedExponent₂) ∪
    (Finset.univ.image TS.rescaledBaseChart.exponent) ∪ (Finset.univ.image zd.radius)
  let cs0z : Finset Ω := Finset.univ.image fun x : Fin TS.ρ × Fin S.denseBlockLength × Fin S.denseBlockLength =>
    residueInKappa S.frame (Hv x.1 x.2.1 x.2.2)
  let Qz : RequirementRules T2 := rulesOfLists S.frame T2 (TS.tower.numBlocks + 1) TS.tower.numBlocks TopZ ReqJZ E0z Pz cs0z
  let CTf : (S.extendedTower.Index → Ω × ℝ) → ℝ := fun d => S.centreBound Cq d
  let Pn : (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun d => {C} ∪
    (Finset.univ.image fun i => TS.chartExponents (Mp d) i - Mp d / 2) ∪
    (Finset.univ.image fun i => TS.chartExponents (Mp d) i - Mp d / 2 + CTf d) ∪
    (Finset.univ.image fun l => Mp d / 2 + TS.adaptedExponent₂ l + CTf d) ∪
    (Finset.univ.image fun x : Fin (S.dim - S.numRoots) × Fin (S.dim - S.numRoots) × Fin (S.dim - S.numRoots) =>
      Mp d / 2 - TS.adaptedExponent₂ x.2.1 - TS.adaptedExponent₂ x.2.2 + TS.adaptedExponent₂ x.1 + CTf d) ∪ {Mp d / 2 - (C + CTf d)}
  let E0n : (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun d => Pn d ∪ {Mp d, Mp d / 2, CTf d}
  let Qn : RequirementRules S.extendedTower := rulesOfLists S.frame S.extendedTower (S.extendedTower.numBlocks + 1) (S.extendedTower.numBlocks + 2) ∅ ∅ E0n Pn ∅
  let Qall : RequirementRules S.extendedTower := ((Qup.union Q0).union Qn).union (hTw.symm ▸ Qz)
  have hQall : Qall.IsAdmissible S.frame := RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible
    (RequirementRules.union_isAdmissible hQup hQ0) (rulesOfLists_isAdmissible _ _ _ _ _ _ _ _ _)) ((isAdmissible_castRules_symm_iff hTw Qz).2 (rulesOfLists_isAdmissible _ _ _ _ _ _ _ _ _))
  have hxCFF : ∀ j, (↑((TS.denseBlockData j).scaledCoeffDerivativeSet C) : Set Ω) ⊆ TS.denseBlockDataNoDeriv.denseHenselAlgebra zd := by
    intro j x hx
    unfold DenseBlockData.scaledCoeffDerivativeSet at hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    obtain ⟨h, hh, rfl⟩ := hx
    exact hm1 j h hh
  have hTopZA : (↑TopZ : Set Ω) ⊆ TS.denseBlockDataNoDeriv.denseHenselAlgebra zd := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.1 hx
      exact hxCFF j hx
    · exact hTopA (Finset.mem_union_right _ hx)
  have hQtop : ∀ d, (↑(Qall.required S.extendedTower.numBlocks d) : Set Ω) ⊆ TS.denseBlockDataNoDeriv.denseHenselAlgebra zd := by
    intro d x hx
    simp only [Qall, RequirementRules.union, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · rw [(hQup.1 S.extendedTower.numBlocks).1 d d0 (fun p hp => absurd p.1.isLt (by omega))] at hx
      exact hTopA (Finset.mem_union_left _ hx)
    · rw [(hQ0lev S.extendedTower.numBlocks (by omega) d).1] at hx; simp at hx
    · simp [Qn, rulesOfLists] at hx
    · obtain ⟨d', hd'⟩ := exists_req_castRules_symm hTw Qz d
      rw [hd'] at hx
      exact hTopZA (rulesOfLists_req_subset S.frame T2 (TS.tower.numBlocks + 1) TS.tower.numBlocks TopZ ReqJZ E0z Pz cs0z (by omega) d' hx)

  obtain ⟨c, Ry, Dsh, hc, hQc, hcz, hT0, hDsh⟩ := existsThickDataWithRules_of_terminalDerivation hDjT S Ξ TS hTS hTw hc2 M C zd hM hCB hCG hC0'
    hzC hrho hzd haKh hm1 hm2 hm3 Qall hQall hQtop
  have hQ123 := RequirementRules.meets_union_left hQc
  have hMR : MeetsTowerChartRules S L Cq c (Mf c.dataPairs) := hQ0m c hc
    (RequirementRules.meets_union_left (RequirementRules.meets_union_left hQ123)) (RequirementRules.meets_union_right (RequirementRules.meets_union_left hQ123))
  obtain ⟨c', hgam, ha, hrho', hkap, hc', hMR', hpres, -, mp, hmp, ζ, hζ, hprim⟩ :=
    towerChartResidueFieldEnlargementExists S hSG L hL Cq hCq c (Mf c.dataPairs) (fun i => (hMf c.dataPairs i).1) hMR
  have hQc' : Qall.Meets c' := hpres Qall hQc
  have hdat : c'.dataPairs = c.dataPairs := by funext p; simp only [TowerChart.dataPairs, ha, hrho']

  set cz' : TowerChart S.frame T2 := chartOfTowerSnoc hTw c' with hcz'
  have hcz'e : cz' = (hTw ▸ c' : TowerChart S.frame T2) := rfl
  have hMz : Qz.Meets cz' := (meets_castRules_symm_iff hTw Qz c').1 (RequirementRules.meets_union_right hQc')
  obtain ⟨hzTop, hzJ, hzE, hzEp, hzcs⟩ := rulesOfLists_meets_spec hMz
  have hMn : Qn.Meets c' := RequirementRules.meets_union_right (RequirementRules.meets_union_left hQc')
  obtain ⟨-, -, hnE, hnEp, -⟩ := rulesOfLists_meets_spec hMn
  obtain ⟨hkz, hLz, hR0z⟩ := cast_kap_lat_R_zero_eq hTw c'
  have hRz : ∀ j, cz'.stageRing j = c'.stageRing j := cast_R_eq hTw c'
  obtain ⟨hgz, haz, hrz, -⟩ := cast_chart_data_eq hTw c c' hgam rfl ha hrho'
  have hczc : chartOfTowerSnoc hTw c = TowerChart.snocOfBlockData (z := S.denseBlock) (rescaledChart Ry TS.towerShift) zd := hcz
  have hJJ : TS.tower.numBlocks ≤ T1.numBlocks := le_rfl
  have hKa2 : T2.stageField S.frame (TS.tower.numBlocks + 1) = algClosureInCompletion S.residueField := by have := hKa; rw [hTw] at this; exact this
  have hLJ2 : T2.stageField S.frame TS.tower.numBlocks = TS.denseBlockDataNoDeriv.towerTopField := BlockTower.L_snoc_of_le T1 S.denseBlock S.frame TS.tower.numBlocks le_rfl
  have hne : TS.tower.numBlocks ≠ TS.tower.numBlocks + 1 := by omega
  have hjt : TS.tower.numBlocks + 1 ≤ T2.numBlocks := le_rfl
  have hjm : TS.tower.numBlocks ≤ T2.numBlocks := Nat.le_succ _

  have hEpz : ∀ e, e ∈ Pz cz'.dataPairs → e ∈ divisibleValueGroup S.residueField → 0 ≤ e → IsChartExponent S c' e := by
    intro e he hG h0
    refine isChartExponent_of_mem_lat hF c' h0 ?_ ?_
    · rw [← hLz]; exact hzE e (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he)))))) hG
    · intro hp; rw [← hR0z]; exact hzEp e he hG hp
  have hEpn : ∀ e, e ∈ Pn c'.dataPairs → e ∈ divisibleValueGroup S.residueField → 0 ≤ e → IsChartExponent S c' e := by
    intro e he hG h0
    exact isChartExponent_of_mem_lat hF c' h0 (hnE e (Finset.mem_union_left _ he) hG) (fun hp => hnEp e he hG hp)
  have hEz : ∀ e, e ∈ E0z cz'.dataPairs → e ∈ divisibleValueGroup S.residueField → e ∈ c'.lattice := fun e he hG => by
    rw [← hLz]; exact hzE e he hG

  have hlamG : ∀ i, lam i ∈ divisibleValueGroup S.residueField := hTS.adaptedExponent₁_mem_divisibleValueGroup
  have hlmG : exponentMax lam ∈ divisibleValueGroup S.residueField := exponentMax_mem_divisibleValueGroup hc2 lam hlamG
  have hspG : exponentSpread lam ∈ divisibleValueGroup S.residueField := exponentSpread_mem_divisibleValueGroup hc2 lam hlamG
  have hrho_pos : ∀ l, 0 < zd.radius l := fun l => by
    rw [hrho l]; linarith [le_exponentMax lam l, hTS.terminalTower_spec.2.2.2.1]
  have hrhoMinG : TS.denseBlockDataNoDeriv.minDenseExponent zd ∈ divisibleValueGroup S.residueField := by
    obtain ⟨l, hl⟩ := TS.denseBlockDataNoDeriv.exists_rhoMin_eq_rho hc2 zd; rw [hl]; exact (hzd l).2.1
  have hxLJ : ∀ γ ∈ divisibleValueGroup S.residueField, S.frame.valuePow γ ∈ TS.denseBlockDataNoDeriv.towerTopField := fun γ hγ => CodimOne.CurvesInputs.xpow_mem_towerTopField TS.denseBlockDataNoDeriv hfree0 hγ
  have ha_norm : ∀ l, ‖zd.center l‖ ≤ Real.exp C := by
    intro l
    have h1 : ‖S.denseBlock l - zd.center l‖ < Real.exp (-zd.radius l) := (coe_lt_nu_iff' _ _).1 (hzd l).2.2
    have h2 : Real.exp (-zd.radius l) ≤ Real.exp C := Real.exp_le_exp.2 (by linarith [hrho_pos l])
    have h3 : ‖S.denseBlock l‖ ≤ Real.exp C := by
      have := (coe_le_nu_iff' _ _).1 (hzC l); rwa [neg_neg] at this
    have e : zd.center l = S.denseBlock l + -(S.denseBlock l - zd.center l) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h3 ?_)
    rw [norm_neg]; exact (h1.trans_le h2).le
  have haO : ∀ l, S.frame.valuePow C * zd.center l ∈ normLeOneIn (T2.stageField S.frame TS.tower.numBlocks) := by
    intro l; rw [hLJ2]
    refine ⟨mul_mem (hxLJ C hCG) (hzd l).1, ?_⟩
    rw [norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF hCG]
    calc Real.exp (-C) * ‖zd.center l‖ ≤ Real.exp (-C) * Real.exp C := by gcongr; exact ha_norm l
      _ = 1 := by rw [← Real.exp_add]; simp
  have hReqJ : ∀ x ∈ ReqJZ, x ∈ normLeOneIn (T2.stageField S.frame TS.tower.numBlocks) → x ∈ cz'.restrict.stageRing T1.numBlocks := fun x hx hO => by
    rw [TowerChart.restrict_R_of_le _ _ le_rfl]; exact hzJ hne hjm x hx hO
  have hAzO : ∀ x ∈ TS.denseBlockDataNoDeriv.denseHenselAlgebra zd, x ∈ normLeOneIn (T2.stageField S.frame (TS.tower.numBlocks + 1)) := by
    intro x hx
    show x ∈ normLeOneIn ((T1.snoc S.denseBlock).stageField S.frame (T1.numBlocks + 1))
    rw [BlockTower.L_snoc_succ]
    exact (hL4p TS.denseBlockDataNoDeriv.towerTopField (isBaseField_towerTopField_of_dFree TS.denseBlockDataNoDeriv hfree0) S.denseBlock hL1.1 zd hzd).2.2.2.1 hx
  have hG_LJ : ∀ j i, G j i ∈ TS.denseBlockDataNoDeriv.towerTopField := fun j i =>
    mul_mem (hxLJ _ (neg_mem (hzd i).2.1)) (hevLJ j (hev j i).1)
  have hHv_LJ : ∀ j i q, Hv j i q ∈ TS.denseBlockDataNoDeriv.towerTopField := fun j i q =>
    mul_mem (hxLJ _ (sub_mem (hzd q).2.1 (hzd i).2.1)) (hevLJ j ((hev j i).2 q))
  have hHvn : ∀ j i q, ‖Hv j i q‖ ≤ 1 := fun j i q => (hL11 j i q).2.1
  have hres : ∀ j i q, residueInKappa S.frame (Hv j i q) ∈ residueCoordAlgClosure S.frame ∧ ‖HvR j i q‖ < 1 := fun j i q =>
    residueInKappa_spec hC1L1.1 hC1L1.2.1 (hHvn j i q)
  have hk0LJ : residueCoordAlgClosure S.frame ≤ TS.denseBlockDataNoDeriv.towerTopField := (residueCoordAlgClosure_le_frameFieldAlgClosure (F := S.frame)).trans (TS.denseBlockDataNoDeriv.tower.L_mono S.frame (Nat.zero_le _))
  have hHvR_LJ : ∀ j i q, HvR j i q ∈ TS.denseBlockDataNoDeriv.towerTopField := fun j i q => sub_mem (hHv_LJ j i q) (hk0LJ (hres j i q).1)
  have hGn : ∀ j i, G j i = 0 ∨ ‖G j i‖ < 1 := fun j i => (hL11 j i i).2.2

  have haz' : cz'.center = (chartOfTowerSnoc hTw c).center := haz
  have hrz' : cz'.radius = (chartOfTowerSnoc hTw c).radius := hrz
  have hgz' : cz'.exponent = (chartOfTowerSnoc hTw c).exponent := hgz
  have hczkap : (chartOfTowerSnoc hTw c).residueField = c.residueField := (cast_kap_lat_R_zero_eq hTw c).1
  have hRykap : c.residueField = Ry.residueField := by rw [← hczkap, hczc]; rfl
  have hRfchart : TS.rescaledBaseChart.IsTowerChart := hfree0.Rf_isChart
  have hetaF : TS.rescaledBaseChart.totalGap < ((1 : ℝ) : EReal) := by
    show (rescaledChart TS.baseChart TS.towerShift).totalGap < _
    have hgG : ∀ p, TS.towerShift p ∈ divisibleValueGroup S.residueField := fun p => by
      have hcl : AddSubmonoid.closure (Set.range TS.frame.frameExponent) ≤ (divisibleValueGroup S.residueField).toAddSubmonoid :=
        AddSubmonoid.closure_le.2 (by rintro _ ⟨l, rfl⟩; exact hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup l)
      exact hcl (hTS.terminalTower_spec.2.2.1 p).1
    rw [rescaledChart_eta hstd TS.tower TS.baseChart TS.towerShift hgG]
    exact hTS.baseChart_spec.2.1.trans_le (EReal.coe_le_coe_iff.2 (min_le_right _ _))
  have hmemA : ∀ l, S.frame.valuePow C * zd.center l ∈ ReqJZ := fun l => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)))))
  have hmemU : ∀ p, TS.rescaledBaseChart.normalizedCoord p ∈ ReqJZ := fun p => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩)))))
  have hadm : ∀ j, (TS.denseBlockData j).IsAdmissibleChart C C zd cz' := by
    intro j
    have hld : cz'.lastBlockData = (chartOfTowerSnoc hTw c).lastBlockData := by unfold TowerChart.lastBlockData; rw [haz', hrz']
    refine ⟨(isChart_cast_iff hTw c').2 hc', hld.trans (by rw [hczc, TowerChart.lastBlockData_snocOfBlockData]), fun p => ?_, ?_, ?_,
      fun l => hReqJ _ (hmemA l) (haO l), fun h hh => ?_, fun q => ?_, ?_, ?_⟩
    · refine hReqJ _ (hmemU p) ?_
      rw [hLJ2]; exact TowerChart.u_mem_normLeOneIn hF TS.rescaledBaseChart hRfchart p
    · refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨i, rfl⟩
      exact hzE _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))) (hRfchart.isBaseChart.exponent_mem i)
    · show TS.baseChart.residueField ≤ cz'.residueField
      have hk' : cz'.residueField = c'.residueField := hkz
      rw [hk']; exact hT0.2.2.1.trans (hRykap ▸ hkap)
    · have hmT : S.frame.valuePow C * h ∈ TopZ :=
        Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, (TS.denseBlockData j).xpow_mul_mem_scaledCoeffDerivativeSet hh⟩)
      exact hzTop hjt _ hmT (hAzO _ (hm1 j h hh))
    · have hnn : 0 ≤ zd.radius q - TS.denseBlockDataNoDeriv.minDenseExponent zd := sub_nonneg.2 (TS.denseBlockDataNoDeriv.rhoMin_le hc2 zd q)
      rcases hnn.lt_or_eq with hp | h0
      · exact (hzEp _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩))) (sub_mem (hzd q).2.1 hrhoMinG) hp).1
      · show S.frame.valuePow (zd.radius q - TS.denseBlockDataNoDeriv.minDenseExponent zd) ∈ _
        rw [← h0, Curves.Local.Derivations.xpow_zero hF]; exact one_mem _
    · rcases hC0'.lt_or_eq with hp | h0
      · exact (hzEp _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))))))) hCG hp).1
      · rw [← h0, Curves.Local.Derivations.xpow_zero hF]; exact one_mem _
    · exact hzE _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))) hrhoMinG

  have hσ : ∀ j, (TS.denseBlockData j).thickExponentDefect cz' ∈ divisibleValueGroup S.residueField ∧ (TS.denseBlockData j).thickExponentDefect cz' < 1 := by
    intro j
    have hrestr := ((TowerChart.isChart_snoc_iff cz').1 (hadm j).isChart).1
    have hσL : (TS.denseBlockData j).thickExponentDefect cz' ∈ cz'.lattice := by
      unfold DenseBlockData.thickExponentDefect
      exact AddSubgroup.sum_mem _ fun p _ =>
        AddSubgroup.sub_mem _ (hrestr.radius_mem_lattice p) ((hadm j).flatChart_lat_le (hRfchart.radius_mem_lattice p))
    obtain ⟨⟨-, hση, -, -⟩, -, -⟩ := Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart S.residueField S.frame (TS.denseBlockData j) (hfreej j) (hL1j j) C C zd cz' (hCB j)
      (Or.inr rfl) (hadm j)
    refine ⟨chart_mem_divisibleValueGroup_of_mem_lat cz' (hadm j).isChart.isBaseChart hσL, ?_⟩
    have := hση.trans_lt hetaF
    exact_mod_cast this
  have hσe : ∀ j, σf cz'.dataPairs = (TS.denseBlockData j).thickExponentDefect cz' := fun j => rfl

  have hmono : ∀ x : Ω, x ∈ TS.denseBlockDataNoDeriv.towerTopField → x ≠ 0 → ‖x‖ < 1 →
      S.frame.valuePow (-addValReal x) * x ∈ ReqJZ → S.frame.valuePow (addValReal x) * x⁻¹ ∈ ReqJZ → addValReal x ∈ Pz cz'.dataPairs →
      cz'.restrict.IsMonomialTimesUnit T1.numBlocks (addValReal x) x := by
    intro x hxL h0 h1 hm1' hm2' hmP
    have hv := addValReal_pos_of_norm_lt_one h0 h1
    have hvG : addValReal x ∈ divisibleValueGroup S.residueField := hD1.1 x h0
    obtain ⟨hu1, hu2⟩ := xpow_neg_addValReal_mul_mem_normLeOneIn_and_inv hF hD1 hxLJ hxL h0
    refine ⟨h0, hzE _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hmP))))))) hvG, hReqJ _ hm1' (hLJ2 ▸ hu1), hReqJ _ hm2' (hLJ2 ▸ hu2), ?_⟩
    rw [abs_of_pos hv, TowerChart.restrict_R_of_le _ 0 (Nat.zero_le _)]
    exact (hzEp _ hmP hvG hv).1
  refine ⟨⟨M, zd, c', Mp c'.dataPairs, L, Cq, g, fpc, aij, Bco, eli, elll, cst, Cev⟩, ?_, hLink⟩
  have hMpG' := hMpG c'.dataPairs
  have hMp2 := hMpb2 c'.dataPairs
  have hCTG : S.centreBound Cq c'.dataPairs ∈ divisibleValueGroup S.residueField := CT_mem_divisibleValueGroup hCq hc'
  have hCT0' := hCT0 c'.dataPairs
  have hhalf : TS.adaptedExponent₂AbsMax ≤ Mp c'.dataPairs / 2 := by linarith
  refine
    { denseExponent_mem_divisibleValueGroup := hM
      denseRadius_eq := hrho
      denseCentres_spec := ⟨hzd, haKh⟩
      denseExponent_clears_denominators := hm1
      denseExponent_ge_tower := hm2
      denseExponent_large := hm3
      evalConst_spec := ⟨hCevG, hEz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))) hCevG, hCev2⟩
      saturatingElement_spec := ⟨hg, hgM⟩
      frameDeriv_expansion := fun j => ⟨(hexp j).1, (hexp j).2.1, hfpc j, haij j, heli j, helll j⟩
      frameCoeff_integral := fun j => ?_
      structConst_spec := ⟨fun i j => (hcst i j).1, hcstL⟩
      ruleList_spec := ⟨hL, hCB, hzC⟩
      tower_shape := Or.inl ⟨hc2, hTw, ?_, ?_⟩
      meetsRules := ⟨?_, dnIsLeadCoeff_of_isLeadingCoeffOfIrreducible S L c' hDnLC (centre_isAlgebraic hS hc'), hCq⟩
      completionExponent_mem_divisibleValueGroup := hMpG'
      completionExponent_ge_listBound := by linarith [hMpb1 c'.dataPairs]
      completionExponent_large := by show 3 * TS.adaptedExponent₂AbsMax + (C + S.centreBound Cq c'.dataPairs) < Mp c'.dataPairs / 2; linarith
      completionExponent_ge_weight := by linarith [hMpb3 c'.dataPairs]
      exponents_mem_lattice := ⟨fun j => hEz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)))))) (hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup j),
        fun i => hEz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))))) (hlamG i),
        fun l => hEz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)))) (hTS.adaptedExponent₂_mem_divisibleValueGroup l),
        hEz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))))) hM,
        hnE _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) hMpG',
        hnE _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (half_mem_divisibleValueGroup hMpG'),
        hEz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))))))))))))) hCG,
        hnE _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hCTG⟩
      powers_mem_maxIdeal := ?_
      exists_primitiveRoot := ⟨mp, hmp, ζ, hζ, hprim⟩ }
  ·
    have htopI : ∀ x ∈ intelS, x ∈ c'.stageRing S.extendedTower.numBlocks := by
      intro x hx
      have h1 := hzTop hjt x (Finset.mem_union_right _ hx)
        (hKa2 ▸ hintelO (Finset.mem_coe.2 hx))
      rw [hRz] at h1; rw [hJ']; exact h1
    exact ⟨fun l => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)))⟩),
      fun q => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩)))⟩),
      fun i => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))⟩),
      fun l l' => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(l, l'), Finset.mem_univ _, rfl⟩)⟩)⟩
  ·
    refine ⟨hadm, fun i => hReqJ _ (hmemA i) (haO i), fun j i => ?_, fun j i q => ?_, fun j => ?_⟩
    · by_cases h0 : G j i = 0
      · exact Or.inl h0
      · exact Or.inr (hmono _ (hG_LJ j i) h0 ((hGn j i).resolve_left h0) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩)))))
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩)))) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩))))))
    · refine ⟨?_, ?_⟩
      · have := hzcs _ (Finset.mem_image.2 ⟨(j, i, q), Finset.mem_univ _, rfl⟩) (hres j i q).1
        exact hkz ▸ this
      · by_cases h0 : HvR j i q = 0
        · exact Or.inl h0
        · exact Or.inr (hmono _ (hHvR_LJ j i q) h0 (hres j i q).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i, q), Finset.mem_univ _, rfl⟩)))
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i, q), Finset.mem_univ _, rfl⟩)) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i, q), Finset.mem_univ _, rfl⟩)))))
    · obtain ⟨hσG, hσ1⟩ := hσ j
      have hg1 : M - exponentMax lam - exponentSpread lam - 2 * C - (TS.denseBlockData j).thickExponentDefect cz' ∈ divisibleValueGroup S.residueField :=
        sub_mem (sub_mem (sub_mem (sub_mem hM hlmG) hspG) (by rw [two_mul]; exact add_mem hCG hCG)) hσG
      have hg2 : M - exponentMax lam - C - (TS.denseBlockData j).thickExponentDefect cz' ∈ divisibleValueGroup S.residueField := sub_mem (sub_mem (sub_mem hM hlmG) hCG) hσG
      have hg3 : Cev - 2 * C - (TS.denseBlockData j).thickExponentDefect cz' ∈ divisibleValueGroup S.residueField :=
        sub_mem (sub_mem hCevG (by rw [two_mul]; exact add_mem hCG hCG)) hσG
      refine ⟨hEpz (M - exponentMax lam - exponentSpread lam - 2 * C - (TS.denseBlockData j).thickExponentDefect cz') (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) hg1 (by linarith),
        hEpz (M - exponentMax lam - C - (TS.denseBlockData j).thickExponentDefect cz') (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hg2 (by linarith [hTS.terminalTower_spec.2.2.2.1]),
        hEpz (Cev - 2 * C - (TS.denseBlockData j).thickExponentDefect cz') (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hg3 (by linarith)⟩
  ·
    refine ⟨Ry, Dsh, ?_, hRykap ▸ hkap, fun p => ?_, hDsh, hT0⟩
    · show cz'.exponent = Ry.exponent
      rw [hgz', hczc]; rfl
    · show cz'.center (T1.castSuccIdx S.denseBlock p) = _ ∧ cz'.radius (T1.castSuccIdx S.denseBlock p) = _
      rw [haz', hrz', hczc]
      exact ⟨(TowerChart.snocOfBlockData_a_castSuccIdx (z := S.denseBlock) (rescaledChart Ry TS.towerShift) zd p).trans rfl,
        (TowerChart.snocOfBlockData_rho_castSuccIdx (z := S.denseBlock) (rescaledChart Ry TS.towerShift) zd p).trans rfl⟩
  ·
    rw [hdat]; exact hMR'
  ·
    have hlm : ∀ q, 0 ≤ exponentMax lam - lam q := fun q => sub_nonneg.2 (le_exponentMax lam q)
    refine ⟨hEpz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))))))) hCG hC0',
      fun q => hEpz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩))))))) (sub_mem hlmG (hlamG q)) (hlm q),
      fun i q => hEpz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, q), Finset.mem_univ _, rfl⟩)))))) (add_mem (sub_mem (hlamG i) (hlamG q)) hspG)
        (by linarith [neg_abs_le (lam i - lam q), exponentSpread_ge_abs_sub lam i q]),
      fun j i h0 => hEpz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩))))) (hD1.1 _ h0) (addValReal_pos_of_norm_lt_one h0 ((hGn j i).resolve_left h0)).le,
      fun j i q h0 => hEpz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i, q), Finset.mem_univ _, rfl⟩)))) (hD1.1 _ h0) (addValReal_pos_of_norm_lt_one h0 (hres j i q).2).le,
      fun i => hEpn _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))))) (sub_mem (Mv_bounds TS hTS hMpG' (hMpb1 _) (hMp0 _) i).1 (half_mem_divisibleValueGroup hMpG'))
        (half_le_Mv TS (hMp0 _) hhalf i),
      fun i => hEpn (TS.chartExponents (Mp c'.dataPairs) i - Mp c'.dataPairs / 2 + S.centreBound Cq c'.dataPairs) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))))
        (add_mem (sub_mem (Mv_bounds TS hTS hMpG' (hMpb1 _) (hMp0 _) i).1 (half_mem_divisibleValueGroup hMpG')) hCTG)
        (by linarith [half_le_Mv TS (hMp0 _) hhalf i]),
      fun l => hEpn (Mp c'.dataPairs / 2 + TS.adaptedExponent₂ l + S.centreBound Cq c'.dataPairs) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)))) (add_mem (add_mem (half_mem_divisibleValueGroup hMpG') (hTS.adaptedExponent₂_mem_divisibleValueGroup l)) hCTG)
        (by linarith [neg_abs_le (TS.adaptedExponent₂ l), abs_le_lam2abs TS l]),
      fun l l' l'' => hEpn (Mp c'.dataPairs / 2 - TS.adaptedExponent₂ l' - TS.adaptedExponent₂ l'' + TS.adaptedExponent₂ l + S.centreBound Cq c'.dataPairs) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(l, l', l''), Finset.mem_univ _, rfl⟩)))
        (add_mem (add_mem (sub_mem (sub_mem (half_mem_divisibleValueGroup hMpG') (hTS.adaptedExponent₂_mem_divisibleValueGroup l')) (hTS.adaptedExponent₂_mem_divisibleValueGroup l''))
          (hTS.adaptedExponent₂_mem_divisibleValueGroup l)) hCTG)
        (by linarith [le_abs_self (TS.adaptedExponent₂ l'), abs_le_lam2abs TS l', le_abs_self (TS.adaptedExponent₂ l''),
          abs_le_lam2abs TS l'', neg_abs_le (TS.adaptedExponent₂ l), abs_le_lam2abs TS l]),
      hEpn _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (sub_mem (half_mem_divisibleValueGroup hMpG') (add_mem hCG hCTG))
        (by show 0 ≤ Mp c'.dataPairs / 2 - (C + S.centreBound Cq c'.dataPairs); linarith)⟩

end Foliation.AllRanks.Local.TerminalCase
