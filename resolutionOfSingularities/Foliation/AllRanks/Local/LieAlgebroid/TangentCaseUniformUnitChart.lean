import Foliation.AllRanks.Local.LieAlgebroid.UniformUnitChartOfTangentStatement
import Foliation.AllRanks.Local.LieAlgebroid.UnboundedAnchorCentredCharts
import Foliation.AllRanks.Local.LieAlgebroid.SnocTowerTopFieldClosure
import Foliation.AllRanks.Local.LieAlgebroid.DenseBlockSetting
import Foliation.AllRanks.Local.LieAlgebroid.TangentCaseResidueDerivation
import Foliation.AllRanks.Local.LieAlgebroid.TangentCaseLogDerivationUnit
import Foliation.AllRanks.Local.LieAlgebroid.LevelZeroAndMonomialUnitRules
import Foliation.AllRanks.Local.RuleLists.ListExistence
import Foliation.AllRanks.Local.RuleLists.ChartRulesMet
import Foliation.AllRanks.Local.TowerCharts.GradedTowerChartLocIndEtale
import Foliation.AllRanks.Local.TerminalCase.ScaledListExists
import Foliation.AllRanks.Local.GradedData.GradedFrameDerivations

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Foliation.Statement
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section

noncomputable def dominatingExponent (S : StrictHenselianSetting k Ω E) (C M0 w : ℝ) (Cq : Ω → ℝ) (d : S.extendedTower.Index → Ω × ℝ) : ℝ :=
  haveI := Classical.propDecidable (S.centreBound Cq d ∈ divisibleValueGroup S.residueField)
  if S.centreBound Cq d ∈ divisibleValueGroup S.residueField then M0 + |C + w| + |C + S.centreBound Cq d| + w else M0 + |C + w| + w

theorem abs_mem_divisibleValueGroup' {K : IntermediateField k Ω} {x : ℝ} (hx : x ∈ divisibleValueGroup K) : |x| ∈ divisibleValueGroup K := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · exact neg_mem hx

theorem dominatingExponent_spec (S : StrictHenselianSetting k Ω E) {C M0 w : ℝ} (Cq : Ω → ℝ) (hC : C ∈ divisibleValueGroup S.residueField) (hM0 : M0 ∈ divisibleValueGroup S.residueField)
    (hM00 : 0 ≤ M0) (hw : w ∈ divisibleValueGroup S.residueField) (hw0 : 0 < w) (d : S.extendedTower.Index → Ω × ℝ) :
    dominatingExponent S C M0 w Cq d ∈ divisibleValueGroup S.residueField ∧ M0 ≤ dominatingExponent S C M0 w Cq d ∧ C + w ≤ dominatingExponent S C M0 w Cq d ∧
      0 < dominatingExponent S C M0 w Cq d ∧ (S.centreBound Cq d ∈ divisibleValueGroup S.residueField → 0 < dominatingExponent S C M0 w Cq d - C - S.centreBound Cq d) := by
  unfold dominatingExponent
  split_ifs with h
  · have h1 := le_abs_self (C + w); have h2 := abs_nonneg (C + S.centreBound Cq d); have h3 := abs_nonneg (C + w)
    have h4 := le_abs_self (C + S.centreBound Cq d)
    refine ⟨add_mem (add_mem (add_mem hM0 (abs_mem_divisibleValueGroup' (add_mem hC hw))) (abs_mem_divisibleValueGroup' (add_mem hC h))) hw,
      by linarith, by linarith, by linarith, fun _ => by linarith⟩
  · have h1 := le_abs_self (C + w); have h3 := abs_nonneg (C + w)
    exact ⟨add_mem (add_mem hM0 (abs_mem_divisibleValueGroup' (add_mem hC hw))) hw, by linarith, by linarith, by linarith,
      fun h' => absurd h' h⟩

theorem nu_eq_coe_addValReal_of_ne_zero {a : Ω} (ha : a ≠ 0) : addVal a = ((addValReal a : ℝ) : EReal) := by
  unfold addVal addValReal; rw [if_neg ha]

end

open LieAlgebroid in

theorem existsUniformUnitChartOfTangent : ExistsUniformUnitChartOfTangent (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S hSG al X hX _hhom hxi hT Mon Pos Div hMon hPos hDiv _hsI hg1
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  obtain ⟨hDstd, hDU⟩ := restrictsToNonzeroDerivation_residueDerivation_and_not_isBoundedDerivation_of_tangent hS hX hT hxi
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std S.residueField S.frame hS.frame_standard
  obtain ⟨n, z, hzK, hzO, hzi, hzs⟩ := integralTranscendenceBasisExists S.residueField S.frame hS.frame_standard S.thickTower hS.extendedTower_spec.1 hS.extendedTower_spec.2.1
  obtain ⟨hE1, hE2⟩ := towerField_top_le_relAlgClosure_adjoin_snoc S.frame S.thickTower z hF hS.extendedTower_spec.1.1
  obtain ⟨hn, hzb, htop, e, he, hmain⟩ := exists_centred_unit_chart_of_not_isBoundedDerivation hS.frame_standard (Statement.residueDerivation S X) hDstd hDU S.thickTower hS.extendedTower_spec.1
    hS.extendedTower_spec.2.1 z hzK hzO hzi hzs _ hE1 hE2
  set S' := withDenseBlock S z with hS'def
  have hSG' : IsGradedStandard S' := isGradedStandard_withDenseBlock hSG z hn hzK hzb htop
  have hS' : S'.IsStandardRings := hSG'.toIsStandardRings
  have hX' : IsLogDerivation S' X := hX
  have hT' : ∀ l : Fin S'.dim, S'.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S' X l = 0 := hT
  have hXev : Statement.residueDerivation S' X = Statement.residueDerivation S X := residueDerivation_withDenseBlock hS hS' hX hT

  obtain ⟨fpc, aij, Bco, eli, elll, hE⟩ :=
    (gradedFrameDerivationsExist S' hSG').2.2.1 X ⟨1, S'.strictHenselization.one_mem, X, hX', (one_smul E X).symm⟩

  obtain ⟨genA, hgenA⟩ := hS'.affineRing_fg
  have hgenA' : (genA : Set E) ⊆ S'.affineRing ∧ Algebra.adjoin k (genA : Set E) = S'.affineRing :=
    ⟨fun x hx => hgenA ▸ Algebra.subset_adjoin hx, hgenA⟩
  choose na nb hna hnb hnab using hS'.residueCoordLift_fraction
  let nd : Finset E := Finset.univ.image (fun p => (na p : E)) ∪ Finset.univ.image (fun p => (nb p : E))
  have hnd : (∀ s ∈ nd, MemRingOutsidePrime S' s) ∧ ∀ p : S'.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S'.residueCoordLift p = a / b := by
    refine ⟨fun s hs => ?_, fun p => ⟨na p, ?_, nb p, ?_, hnab p⟩⟩
    · simp only [nd, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨na p, rfl, hna p⟩
      · exact ⟨nb p, rfl, hnb p⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  choose sI hsI using exists_memRingOutsidePrime_mul_param_isIntegral hS'
  obtain ⟨g1, hg1M, hg1w, hg1P⟩ := hg1
  have hg1' : g1 ∈ Mon ∧ MemRingOutsidePrime S' g1 ∧ 0 < realValuation S' g1 ∧ realValuation S' g1 ∈ Pos := ⟨hg1M, hMon g1 hg1M, hg1w, hg1P⟩
  let cof : Finset E :=
    ((Finset.univ : Finset (S'.CoordIndex × Fin S'.dim)).image (fun x => fpc x.1 x.2) ∪
      (Finset.univ : Finset (Fin S'.dim × Fin S'.dim)).image (fun x => aij x.1 x.2)) ∪
    ((Finset.univ : Finset (Fin S'.dim × Fin S'.dim)).image (fun x => eli x.1 x.2) ∪
      (Finset.univ : Finset (Fin S'.dim × Fin S'.dim × Fin S'.dim)).image (fun x => elll x.1 x.2.1 x.2.2))
  let scaled : Finset E := Div.biUnion (fun dd => Finset.univ.image (cofactors S' dd)) ∪ cof
  have hdco : ∀ dd ∈ Div, dd = ∑ i, S'.regularParams i * cofactors S' dd i ∧
      ∀ i, cofactors S' dd i ∈ S'.kummerNormalization ∧ cofactors S' dd i ∈ scaled := by
    intro dd hdd
    obtain ⟨a, rfl, ha⟩ := hDiv dd hdd
    obtain ⟨h1, h2⟩ := cofactors_spec S' hS' a ha
    refine ⟨h1, fun i => ⟨h2 i, ?_⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hdd, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  obtain ⟨-, -, -, hE4, hE5, hE6, hE7, hE8⟩ := id hE
  have hcof : ∀ h ∈ cof, h ∈ S'.strictHenselization := by
    intro h hh
    simp only [cof, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with (⟨x, rfl⟩ | ⟨x, rfl⟩) | (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact hE4 _ _
    · exact hE5 _ _
    · exact hE6 _ _
    · exact hE7 _ _ _
  have hscaled : ∀ h ∈ scaled, h ∈ S'.strictHenselization := by
    intro h hh
    rcases Finset.mem_union.1 hh with hh | hh
    · obtain ⟨dd, hdd, hh⟩ := Finset.mem_biUnion.1 hh
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hh
      exact hS'.kummerNormalization_le ((hdco dd hdd).2 i).1
    · exact hcof h hh
  obtain ⟨C, M0, S0, Dn0, Mx, hOK⟩ := exists_towerChartList_isValid S' hSG' Mon Pos Div genA nd sI g1 (cofactors S') scaled
    hMon hPos hDiv hgenA' hnd hsI hg1' hdco hscaled
  refine ⟨S', hSG', sameBaseData_withDenseBlock S z, ⟨Mon, Pos, Div, genA, nd, sI, g1, cofactors S', scaled, C, M0, S0, Dn0, Mx⟩,
    hOK, rfl, rfl, rfl, fun Dn hDn => ?_⟩

  set L' : TowerChartList S' := ⟨Mon, Pos, Div, genA, nd, sI, g1, cofactors S', scaled, C, M0, S0, Dn, Mx⟩ with hL'def
  have hL' : L'.IsValid := { hOK with towerDenominator_spec := hDn }
  set Cq := frameNegValuationSum' S' with hCqdef
  have hCq : S'.IsCentreBoundAdmissible Cq := isCentreBoundAdmissible_frameNegValuationSum' hS'
  obtain ⟨Qup, hQupR, hQ0all⟩ := exists_rules_forcing_meetsTowerChartRules S' hSG' L' hL' Cq hCq
  have hCG : C ∈ divisibleValueGroup S'.residueField := hOK.scaleConstant_spec.1
  have hM0G : M0 ∈ divisibleValueGroup S'.residueField := hOK.minScale_spec.1
  have hM00 : 0 ≤ M0 := hOK.minScale_spec.2.1
  have hwG : realValuation S' g1 ∈ divisibleValueGroup S'.residueField := (hPos _ hg1P).1
  set w := realValuation S' g1 with hwdef
  set Mb : (S'.extendedTower.Index → Ω × ℝ) → ℝ := fun d => dominatingExponent S' C M0 w Cq d with hMbdef
  have hMb : ∀ d, Mb d ∈ divisibleValueGroup S'.residueField ∧ M0 ≤ Mb d ∧ C + w ≤ Mb d ∧ 0 < Mb d ∧
      (S'.centreBound Cq d ∈ divisibleValueGroup S'.residueField → 0 < Mb d - C - S'.centreBound Cq d) := fun d => dominatingExponent_spec S' Cq hCG hM0G hM00 hwG hg1w d
  let Mf : (S'.extendedTower.Index → Ω × ℝ) → Fin S'.dim → ℝ := fun d i => if (i : ℕ) < S'.numRoots then 2 * Mb d else Mb d
  have hMf : ∀ d i, Mf d i ∈ divisibleValueGroup S'.residueField ∧ L'.minScale ≤ Mf d i ∧ L'.scaleConstant + realValuation S' L'.positiveMonomial ≤ Mf d i := by
    intro d i
    obtain ⟨h1, h2, h3, h4, -⟩ := hMb d
    show (if (i : ℕ) < S'.numRoots then 2 * Mb d else Mb d) ∈ divisibleValueGroup S'.residueField ∧
      M0 ≤ (if (i : ℕ) < S'.numRoots then 2 * Mb d else Mb d) ∧ C + w ≤ (if (i : ℕ) < S'.numRoots then 2 * Mb d else Mb d)
    split_ifs
    · refine ⟨by rw [two_mul]; exact add_mem h1 h1, by linarith, by linarith⟩
    · exact ⟨h1, h2, h3⟩
  obtain ⟨Q0, hQ0R, -, hQ0meet⟩ := hQ0all Mf hMf

  let vals : Finset Ω :=
    (Finset.univ.filter (fun i : Fin S'.dim => (i : ℕ) < S'.numRoots ∧ Statement.derivParamLogResidue S' X i ≠ 0)).image (Statement.derivParamLogResidue S' X) ∪
    ((Finset.univ : Finset (Fin S'.dim × Fin S'.dim)).filter (fun x => S'.residueEval (Bco x.1 x.2) ≠ 0)).image
      (fun x => S'.residueEval (Bco x.1 x.2))
  have hvals : ∀ h ∈ vals, h ∈ algClosureInCompletion S'.residueField ∧ h ≠ 0 := by
    intro h hh
    simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨i, ⟨hi, h0⟩, rfl⟩ | ⟨x, h0, rfl⟩
    · exact ⟨mem_Ka_of_mem_intermediateField S'.residueField (hS'.residueEval_mem_residueField _ (derivParamLogCoeff_mem_osharp hX' hi)), h0⟩
    · exact ⟨hS'.residueEval_mem _ (hE8 x.1 x.2).1, h0⟩
  have htop' : S'.extendedTower.stageField S'.frame S'.extendedTower.numBlocks = algClosureInCompletion S'.residueField := htop
  obtain ⟨Qm, hQmR, hQm⟩ := exists_rules_monoUnit_of_finset' hF htop' hD1 vals hvals

  let g0 : ℝ → (S'.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun γ d =>
    (({-γ, Mb d} ∪ (if S'.centreBound Cq d ∈ divisibleValueGroup S'.residueField then {Mb d - C - S'.centreBound Cq d} else ∅)) ∪
      vals.image (fun v => addValReal v - γ)).filter (fun x => x ∈ divisibleValueGroup S'.residueField ∧ 0 < x)
  let Q : ℝ → RequirementRules S'.extendedTower := fun γ =>
    ((Qup.union Q0).union Qm).union (levelZeroRules' S'.extendedTower (fun d => {Mb d}) (g0 γ))
  have hQ : ∀ γ, (Q γ).IsAdmissible S'.frame := fun γ =>
    RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible hQupR hQ0R) hQmR)
      (levelZeroRules'_isAdmissible _ _ (fun d e he => by rw [Finset.mem_singleton] at he; rw [he]; exact (hMb d).1)
        (fun d e he => (Finset.mem_filter.1 he).2))
  have hGam : GammaOnlyAtLevelZero Q := by
    intro γ γ' j hj
    have hj0 : j ≠ 0 := by omega
    refine ⟨rfl, rfl, ?_, rfl⟩
    funext d
    simp [Q, RequirementRules.union, levelZeroRules', hj0]

  let B : ℝ := e + ∑ v ∈ vals, |addValReal v|
  obtain ⟨Mz, hMz, hMzB, c, hc, hγL, hmeet, hcent, θ, hθL, hθ, t0, hu1, hu2, hu3⟩ := hmain B Q hQ hGam
  have hmU : Qup.Meets c := RequirementRules.meets_union_left (RequirementRules.meets_union_left (RequirementRules.meets_union_left hmeet))
  have hm0 : Q0.Meets c := RequirementRules.meets_union_right (RequirementRules.meets_union_left (RequirementRules.meets_union_left hmeet))
  have hmm : Qm.Meets c := RequirementRules.meets_union_right (RequirementRules.meets_union_left hmeet)
  obtain ⟨hlf, hlg⟩ := levelZeroRules'_meets (RequirementRules.meets_union_right hmeet)
  have hR : MeetsTowerChartRules S' L' Cq c (Mf c.dataPairs) := hQ0meet c hc hmU hm0
  obtain ⟨-, -, -, hL5, -, -, -, -, -, -, ⟨hEC, hECT, -, -, ht8q⟩, -⟩ := id hR
  set Mv := Mf c.dataPairs with hMvdef
  set MB := Mb c.dataPairs with hMBdef
  have hMΓ : ∀ i, Mv i ∈ divisibleValueGroup S'.residueField := fun i => (hMf c.dataPairs i).1
  set γ := e - Mz with hγdef
  have hγG : γ ∈ divisibleValueGroup S'.residueField := sub_mem he hMz
  have hCTG : S'.centreBound Cq c.dataPairs ∈ divisibleValueGroup S'.residueField := EvalLiftAlgebra.lat_le_divisibleValueGroup hc _ hECT.1
  have hB0 : 0 ≤ ∑ v ∈ vals, |addValReal v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnegγ : 0 < -γ := by
    have : B < Mz := hMzB
    simp only [hγdef]; simp only [B] at this; linarith
  have hvγ : ∀ v ∈ vals, 0 < addValReal v - γ := fun v hv => by
    have h1 : |addValReal v| ≤ ∑ v ∈ vals, |addValReal v| := Finset.single_le_sum (f := fun v => |addValReal v|) (fun _ _ => abs_nonneg _) hv
    have h2 := neg_abs_le (addValReal v)
    have : B < Mz := hMzB
    simp only [hγdef]; simp only [B] at this; linarith
  have hin : ∀ x, (x = -γ ∨ x = MB ∨ (S'.centreBound Cq c.dataPairs ∈ divisibleValueGroup S'.residueField ∧ x = MB - C - S'.centreBound Cq c.dataPairs) ∨
      ∃ v ∈ vals, x = addValReal v - γ) → x ∈ divisibleValueGroup S'.residueField → 0 < x → S'.frame.valuePow x ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    intro x hx hxG hx0
    apply hlg
    refine Finset.mem_filter.2 ⟨?_, hxG, hx0⟩
    rcases hx with rfl | rfl | ⟨hct, rfl⟩ | ⟨v, hv, rfl⟩
    · simp
    · simp [hMBdef]
    · simp [hct, hMBdef]
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  obtain ⟨hMBG, -, -, hMB0, hMBpos⟩ := hMb c.dataPairs
  have hxγ : S'.frame.valuePow (-γ) ∈ c.stageRing 0 := (hin _ (Or.inl rfl) (neg_mem hγG) hnegγ).1
  have hxMb : S'.frame.valuePow MB ∈ c.stageRing 0 := (hin _ (Or.inr (Or.inl rfl)) hMBG hMB0).1
  have hMbL : MB ∈ c.lattice := hlf MB (Finset.mem_singleton_self _)
  have hNpos : 0 < MB - C - S'.centreBound Cq c.dataPairs := hMBpos hCTG
  have hN : S'.frame.valuePow (MB - C - S'.centreBound Cq c.dataPairs) ∈ c.stageRing 0 :=
    (hin _ (Or.inr (Or.inr (Or.inl ⟨hCTG, rfl⟩))) (sub_mem (sub_mem hMBG hCG) hCTG) hNpos).1
  have hmono : ∀ v ∈ vals, S'.frame.valuePow (-γ) * v ∈ c.stageRing S'.extendedTower.numBlocks := by
    intro v hv
    obtain ⟨hvK, hv0⟩ := hvals v hv
    obtain ⟨-, -, hA, -, -⟩ := hQm c hmm v hv
    have hvG : addValReal v ∈ divisibleValueGroup S'.residueField := hD1.1 v hv0
    have hx := (hin _ (Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))) (sub_mem hvG hγG) (hvγ v hv)).1
    have hF' : S'.frame.IsMonomialFrame := hF
    have e0 : S'.frame.valuePow (addValReal v - γ) * S'.frame.valuePow (-addValReal v) = S'.frame.valuePow (-γ) := by
      rw [← hF'.valuePow_add _ (sub_mem hvG hγG) _ (neg_mem hvG)]; congr 1; ring
    have e1 : S'.frame.valuePow (-γ) * v = S'.frame.valuePow (addValReal v - γ) * (S'.frame.valuePow (-addValReal v) * v) := by
      rw [← mul_assoc, e0]
    rw [e1]
    exact (c.stageRing _).mul_mem (c.R_mono (Nat.zero_le _) hx) hA
  have habar : ∀ i : Fin S'.dim, (i : ℕ) < S'.numRoots → S'.frame.valuePow (-γ) * Statement.derivParamLogResidue S' X i ∈ c.stageRing S'.extendedTower.numBlocks := by
    intro i hi
    by_cases h0 : Statement.derivParamLogResidue S' X i = 0
    · rw [h0, mul_zero]; exact (c.stageRing _).zero_mem
    · refine hmono _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, ?_, rfl⟩))
      simp [hi, h0]
  have hBco : ∀ l l', S'.frame.valuePow (-γ) * S'.residueEval (Bco l l') ∈ c.stageRing S'.extendedTower.numBlocks := by
    intro l l'
    by_cases h0 : S'.residueEval (Bco l l') = 0
    · rw [h0, mul_zero]; exact (c.stageRing _).zero_mem
    · refine hmono _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(l, l'), ?_, rfl⟩))
      simp [h0]
  have hGL1 := (TowerCharts.gradedTowerChartCondAAndLocIndEtale S' hSG' L' hL' Cq hCq c Mv hMΓ hR).1
  have hsc : ∀ h ∈ cof, S'.liftedMonomial C * h ∈ S'.chartScaledHenselization c Mv := fun h hh =>
    hGL1 (Set.mem_union_right _ ⟨h, Finset.mem_union_right _ hh, rfl⟩)
  have hlist : ∀ h, ((∃ p j, h = fpc p j) ∨ (∃ i j, h = aij i j) ∨ (∃ l i, h = eli l i) ∨
      (∃ l l' l'', h = elll l l' l'')) → S'.liftedMonomial C * h ∈ S'.chartScaledHenselization c Mv := by
    rintro h (⟨p, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨l, i, rfl⟩ | ⟨l, l', l'', rfl⟩) <;> refine hsc _ ?_ <;> simp [cof]
  have hθX : ∀ a ∈ algClosureInCompletion S'.residueField, derivationToFun θ a = S'.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S' X) a := by
    intro a ha
    have haL : a ∈ (S.thickTower.snoc z).stageField S.frame (S.thickTower.snoc z).numBlocks := htop ▸ ha
    rw [hXev, derivationToFun_apply_of_mem θ haL, hθ ⟨a, haL⟩, show Mz - e = -γ by rw [hγdef]; ring]
    rfl
  have hMv1 : ∀ i : Fin S'.dim, (i : ℕ) < S'.numRoots → Mv i = 2 * MB := fun i hi => by
    show (if (i : ℕ) < S'.numRoots then 2 * Mb c.dataPairs else Mb c.dataPairs) = 2 * Mb c.dataPairs; rw [if_pos hi]
  have hMv2 : ∀ l : Fin S'.dim, S'.numRoots ≤ (l : ℕ) → Mv l = MB := fun l hl => by
    show (if (l : ℕ) < S'.numRoots then 2 * Mb c.dataPairs else Mb c.dataPairs) = Mb c.dataPairs; rw [if_neg (not_lt.2 hl)]
  obtain ⟨hLam, hUnit⟩ := rescaled_mem_lam_and_isUnit_apply_up hS' hX' hT' hE hc hCq hL5 hCG hECT.2 (fun p => (ht8q p).2.1.2) hMv1 hMv2
    hMbL hMB0.le hxMb hlist hN hNpos hγG hxγ θ hθL hθX habar hBco
  obtain ⟨-, h7, -⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS'
  set p0 := S.thickTower.lastIdx z t0 with hp0
  have hu : c.normalizedCoord p0 ∈ c.stageRing S'.extendedTower.numBlocks := TowerChart.u_mem_R c p0 p0.1.isLt
  have huL : c.normalizedCoord p0 ∈ (S.thickTower.snoc z).stageField S.frame (S.thickTower.snoc z).numBlocks := htop ▸ (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS' h7 hc hu)
  have hθu : derivationToFun θ (c.normalizedCoord p0) = S.frame.valuePow (Mz - e) * derivationToFun (Statement.residueDerivation S X) (c.normalizedCoord p0) := by
    rw [derivationToFun_apply_of_mem θ huL, hθ ⟨_, huL⟩]
  refine ⟨Cq, hCq, c, Mv, hMΓ, hR, γ, hγL, hLam, S'.residueEvalInv (c.normalizedCoord p0), Or.inr ⟨p0, rfl, fun _ a' ha' hne => ?_⟩,
    hUnit _ hu (by have := hu1; rwa [← hθu] at this) (by have := hu2; rwa [← hθu] at this)
      (by have := hu3; rwa [← hθu] at this)⟩
  letI : Algebra (S'.lowerTowerField p0.1) Ω := (S'.lowerTowerField p0.1).toAlgebra
  letI : Module.IsTorsionFree (S'.lowerTowerField p0.1) Ω := DivisionSemiring.to_moduleIsTorsionFree
  have h := (hcent t0).2 a' (Polynomial.mem_rootSet.1 ha').2 hne
  rw [(hcent t0).1]
  rw [nu_eq_coe_addValReal_of_ne_zero (sub_ne_zero.2 (Ne.symm hne))] at h
  exact EReal.coe_le_coe_iff.1 h

end Foliation.AllRanks.Local.LieAlgebroid
