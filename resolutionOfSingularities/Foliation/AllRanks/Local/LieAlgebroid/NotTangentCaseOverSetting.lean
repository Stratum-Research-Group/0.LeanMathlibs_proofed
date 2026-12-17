import Foliation.AllRanks.Local.LieAlgebroid.NotTangentChartCase
import Foliation.AllRanks.Local.TowerCharts.TowerChartExistence
import Foliation.AllRanks.Local.TowerCharts.GradedTowerChartLocIndEtale
import Foliation.Curves.Local.BoundedCase.GoodChartOfNormalisation
import Foliation.Curves.Local.BoundedCase.SnocCharts

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase GradedData RuleLists TowerCharts Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section Rules

variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

open Classical in

noncomputable def levelZeroRules (T : BlockTower Ω) (f g : (T.Index → Ω × ℝ) → Finset ℝ) : RequirementRules T :=
  ⟨fun _ _ => ∅, fun j d => if j = 0 then f d else ∅, fun j d => if j = 0 then g d else ∅, fun _ _ => ∅⟩

theorem levelZeroRules_isAdmissible (f g : (T.Index → Ω × ℝ) → Finset ℝ) (hf : ∀ d, ∀ e ∈ f d, e ∈ divisibleValueGroup K)
    (hg : ∀ d, ∀ e ∈ g d, e ∈ divisibleValueGroup K ∧ 0 < e) : (levelZeroRules T f g).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun d d' h => ?_, fun d d' h => ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have : d = d' := funext fun p => h p (Nat.zero_le _)
      rw [this]
    · simp [levelZeroRules, hj]
  · by_cases hj : j = 0
    · subst hj
      have : d = d' := funext fun p => h p (Nat.zero_le _)
      rw [this]
    · simp [levelZeroRules, hj]
  · intro j d x hx; simp [levelZeroRules] at hx
  · intro j d e he
    by_cases hj : j = 0
    · simp only [levelZeroRules, hj, if_true] at he; exact hf d e he
    · simp [levelZeroRules, hj] at he
  · intro j d e he
    by_cases hj : j = 0
    · simp only [levelZeroRules, hj, if_true] at he; exact hg d e he
    · simp [levelZeroRules, hj] at he
  · intro j d x hx; simp [levelZeroRules] at hx

theorem levelZeroRules_meets {f g : (T.Index → Ω × ℝ) → Finset ℝ} {c : TowerChart F T} (h : (levelZeroRules T f g).Meets c) :
    (∀ e ∈ f c.dataPairs, e ∈ c.lattice) ∧ ∀ e ∈ g c.dataPairs, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := by
  obtain ⟨-, h2, h3, -⟩ := h 0 (Nat.zero_le _)
  exact ⟨fun e he => h2 e (by simpa [levelZeroRules] using he), fun e he => h3 e (by simpa [levelZeroRules] using he)⟩

theorem oCRules_empty_isAdmissible : (RequirementRules.empty T).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
    intro j d <;> simp [RequirementRules.empty]

theorem exists_rules_monoUnit_of_finset (hF : F.IsMonomialFrame) (htop : T.stageField F T.numBlocks = algClosureInCompletion K) (hD1 : ValueGroupAndRankBounds K F) (s : Finset Ω)
    (hs : ∀ h ∈ s, h ∈ algClosureInCompletion K ∧ h ≠ 0) :
    ∃ Q : RequirementRules T, Q.IsAdmissible F ∧ ∀ c : TowerChart F T, Q.Meets c → ∀ h ∈ s, c.IsMonomialTimesUnit T.numBlocks (addValReal h) h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨RequirementRules.empty T, oCRules_empty_isAdmissible, fun _ _ h hh => absurd hh (Finset.notMem_empty h)⟩
  | insert a s ha ih =>
    obtain ⟨Q, hQ, hm⟩ := ih fun h hh => hs h (Finset.mem_insert_of_mem hh)
    obtain ⟨haK, ha0⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨Q.union (monomialUnitRule (F := F) T a), RequirementRules.union_isAdmissible hQ
      (monomialUnitRule_isAdmissible hF htop haK ha0 (hD1.1 a ha0)), fun c hc h hh => ?_⟩
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact monomialUnitRule_meets hF ha0 (RequirementRules.meets_union_right hc)
    · exact hm c (RequirementRules.meets_union_left hc) h hh

end Rules

section Main

variable {E : Type u} [Field E] [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem mem_ka_of_mem (K : IntermediateField k Ω) {a : Ω} (ha : a ∈ K) : a ∈ algClosureInCompletion K := by
  show a ∈ (algebraicClosure K Ω).restrictScalars k
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨a, ha⟩ : K)

theorem abs_mem_divisibleValueGroup {K : IntermediateField k Ω} {x : ℝ} (hx : x ∈ divisibleValueGroup K) : |x| ∈ divisibleValueGroup K := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · exact neg_mem hx

noncomputable def exponentOfEA (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (Cq : Ω → ℝ) (eA : ℝ) (d : S.extendedTower.Index → Ω × ℝ) : ℝ :=
  haveI := Classical.propDecidable (S.centreBound Cq d ∈ divisibleValueGroup S.residueField)
  if (S.centreBound Cq d ∈ divisibleValueGroup S.residueField) then L.minScale + |L.scaleConstant + realValuation S L.positiveMonomial| + |eA + L.scaleConstant + S.centreBound Cq d| + realValuation S L.positiveMonomial
  else L.minScale + |L.scaleConstant + realValuation S L.positiveMonomial| + realValuation S L.positiveMonomial

noncomputable def exponentVecOfEA (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (Cq : Ω → ℝ) (eA : ℝ) (d : S.extendedTower.Index → Ω × ℝ) :
    Fin S.dim → ℝ :=
  fun i => if (i : ℕ) < S.numRoots then 2 * exponentOfEA S L Cq eA d else exponentOfEA S L Cq eA d

theorem minParamResidueValuation_eq_valuation_of_min {X : Derivation k E E} {l0 : Fin S.dim} (hl0 : S.numRoots ≤ (l0 : ℕ)) (h0 : Statement.derivParamResidue S X l0 ≠ 0)
    (hmin : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l ≠ 0 → addValReal (Statement.derivParamResidue S X l0) ≤ addValReal (Statement.derivParamResidue S X l)) :
    Statement.minParamResidueValuation S X = ((addValReal (Statement.derivParamResidue S X l0) : ℝ) : EReal) := by
  have hnu : ∀ a : Ω, a ≠ 0 → addVal a = ((addValReal a : ℝ) : EReal) := fun a ha => by simp [addVal, addValReal, ha]
  apply le_antisymm
  · refine iInf_le_of_le l0 ?_
    rw [if_pos hl0, hnu _ h0]
  · refine le_iInf fun l => ?_
    by_cases hl : S.numRoots ≤ (l : ℕ)
    · rw [if_pos hl]
      by_cases hz : Statement.derivParamResidue S X l = 0
      · rw [hz]; simp [addVal]
      · rw [hnu _ hz]; exact EReal.coe_le_coe_iff.2 (hmin l hl hz)
    · rw [if_neg hl]; exact le_top

theorem exists_chart_unit_of_derivParam_tail_ne_zero (hSG : IsGradedStandard S) (L : TowerChartList S) (hL : L.IsValid) (Cq : Ω → ℝ) (hCq : S.IsCentreBoundAdmissible Cq)
    (X : Derivation k E E) (hX : IsLogDerivation S X) (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E)
    (Bco eli : Fin S.dim → Fin S.dim → E) (elll : Fin S.dim → Fin S.dim → Fin S.dim → E)
    (hE : HasCoefficientExpansions S X fpc aij Bco eli elll) (hsc : ∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, h ∈ L.scaledList)
    (hA : ∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ Statement.derivParamResidue S X l ≠ 0) :
    ∃ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) ∧ MeetsTowerChartRules S L Cq c M ∧
      (∃ mp : ℕ, ClearsExponentDenominators S c mp ∧ ∃ ζ ∈ c.residueField, IsPrimitiveRoot ζ mp) ∧
      ∃ γ ∈ c.lattice, MemMonomialMulLogDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M) (S.liftedMonomial γ) X ∧
        ∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ IsUnitInSubalgebra (S.chartScaledHenselization c M) (S.liftedMonomial (-γ) * X (S.scaledParam M l)) := by
  classical
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  haveI : CharZero k := hS.charZero
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have htop : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

  set idx : Finset (Fin S.dim) := Finset.univ.filter (fun l : Fin S.dim => S.numRoots ≤ (l : ℕ) ∧ Statement.derivParamResidue S X l ≠ 0) with hidx
  have hne : idx.Nonempty := by
    obtain ⟨l, hl, h0⟩ := hA; exact ⟨l, by simp [hidx, hl, h0]⟩
  obtain ⟨l0, hl0, hmin⟩ := idx.exists_min_image (fun l => addValReal (Statement.derivParamResidue S X l)) hne
  have hl0' : S.numRoots ≤ (l0 : ℕ) ∧ Statement.derivParamResidue S X l0 ≠ 0 := by simpa [hidx] using hl0
  have hmin' : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l ≠ 0 → addValReal (Statement.derivParamResidue S X l0) ≤ addValReal (Statement.derivParamResidue S X l) :=
    fun l hl hz => hmin l (by simp [hidx, hl, hz])
  set eA : ℝ := addValReal (Statement.derivParamResidue S X l0) with heAdef
  have heA : (Statement.minParamResidueValuation S X).toReal = eA := by rw [minParamResidueValuation_eq_valuation_of_min hl0'.1 hl0'.2 hmin']; rfl
  have heAΓ : eA ∈ divisibleValueGroup S.residueField := hD1.1 _ hl0'.2
  have hEΓ : ∀ l, Statement.derivParamResidue S X l ≠ 0 → addValReal (Statement.derivParamResidue S X l) ∈ divisibleValueGroup S.residueField := fun l h => hD1.1 _ h
  have hEKa : ∀ l, Statement.derivParamResidue S X l ∈ algClosureInCompletion S.residueField := fun l =>
    mem_ka_of_mem S.residueField (hS.residueEval_mem_residueField _ (hX.1 _ (hS.regularParams_mem l)))

  obtain ⟨hg1M, -, hg1pos, hg1P⟩ := hL.positiveMonomial_spec
  have hwΓ : realValuation S L.positiveMonomial ∈ divisibleValueGroup S.residueField := (hL.positiveValues_spec _ hg1P).1
  obtain ⟨hCΓ, hC0, -⟩ := hL.scaleConstant_spec
  obtain ⟨hM0Γ, hM00, -⟩ := hL.minScale_spec
  have hMΓ : ∀ d, exponentOfEA S L Cq eA d ∈ divisibleValueGroup S.residueField := by
    intro d; unfold exponentOfEA; split_ifs with h
    · exact add_mem (add_mem (add_mem hM0Γ (abs_mem_divisibleValueGroup (add_mem hCΓ hwΓ)))
        (abs_mem_divisibleValueGroup (add_mem (add_mem heAΓ hCΓ) h))) hwΓ
    · exact add_mem (add_mem hM0Γ (abs_mem_divisibleValueGroup (add_mem hCΓ hwΓ))) hwΓ
  have hMge : ∀ d, L.minScale ≤ exponentOfEA S L Cq eA d ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ exponentOfEA S L Cq eA d ∧ 0 < exponentOfEA S L Cq eA d := by
    intro d; unfold exponentOfEA; split_ifs with h
    · have h1 := le_abs_self (L.scaleConstant + realValuation S L.positiveMonomial); have h2 := abs_nonneg (eA + L.scaleConstant + S.centreBound Cq d)
      have h3 := abs_nonneg (L.scaleConstant + realValuation S L.positiveMonomial)
      refine ⟨by linarith, by linarith, by linarith⟩
    · have h1 := le_abs_self (L.scaleConstant + realValuation S L.positiveMonomial); have h3 := abs_nonneg (L.scaleConstant + realValuation S L.positiveMonomial)
      refine ⟨by linarith, by linarith, by linarith⟩
  have hMgt : ∀ d, S.centreBound Cq d ∈ divisibleValueGroup S.residueField → eA + L.scaleConstant + S.centreBound Cq d < exponentOfEA S L Cq eA d := by
    intro d h; unfold exponentOfEA; rw [if_pos h]
    have h1 := le_abs_self (eA + L.scaleConstant + S.centreBound Cq d); have h3 := abs_nonneg (L.scaleConstant + realValuation S L.positiveMonomial)
    linarith
  have hMf : ∀ d i, exponentVecOfEA S L Cq eA d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ exponentVecOfEA S L Cq eA d i ∧
      L.scaleConstant + realValuation S L.positiveMonomial ≤ exponentVecOfEA S L Cq eA d i := by
    intro d i
    obtain ⟨h1, h2, h3⟩ := hMge d
    unfold exponentVecOfEA; split_ifs
    · refine ⟨?_, by linarith, by linarith⟩
      rw [two_mul]; exact add_mem (hMΓ d) (hMΓ d)
    · exact ⟨hMΓ d, h1, h2⟩

  let g0 : (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun d =>
    {exponentOfEA S L Cq eA d / 2} ∪ (if S.centreBound Cq d ∈ divisibleValueGroup S.residueField then {exponentOfEA S L Cq eA d - eA - L.scaleConstant - S.centreBound Cq d} else ∅) ∪
      (idx.filter (fun l => eA < addValReal (Statement.derivParamResidue S X l))).image (fun l => addValReal (Statement.derivParamResidue S X l) - eA)
  have hQ0 : (levelZeroRules S.extendedTower (fun d => {exponentOfEA S L Cq eA d / 2}) g0).IsAdmissible S.frame := by
    refine levelZeroRules_isAdmissible _ _ (fun d e he => ?_) (fun d e he => ?_)
    · rw [Finset.mem_singleton] at he; subst he; exact half_mem_divisibleValueGroup (hMΓ d)
    · simp only [g0, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter] at he
      rcases he with (rfl | he) | ⟨l, ⟨hl, hlt⟩, rfl⟩
      · exact ⟨half_mem_divisibleValueGroup (hMΓ d), by linarith [(hMge d).2.2]⟩
      · split_ifs at he with h
        · rw [Finset.mem_singleton] at he; subst he
          exact ⟨sub_mem (sub_mem (sub_mem (hMΓ d) heAΓ) hCΓ) h, by linarith [hMgt d h]⟩
        · simp at he
      · have hl' : S.numRoots ≤ (l : ℕ) ∧ Statement.derivParamResidue S X l ≠ 0 := by simpa [hidx] using hl
        exact ⟨sub_mem (hEΓ l hl'.2) heAΓ, by linarith⟩
  obtain ⟨Qm, hQm, hmono⟩ := exists_rules_monoUnit_of_finset hF htop hD1 (idx.image (Statement.derivParamResidue S X)) (by
    intro h hh
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hh
    have hl' : S.numRoots ≤ (l : ℕ) ∧ Statement.derivParamResidue S X l ≠ 0 := by simpa [hidx] using hl
    exact ⟨hEKa l, hl'.2⟩)
  obtain ⟨c, hc, hmeet, hR, mp, hmp, ζ, hζ, hprim⟩ := towerChartExists S hSG L hL Cq hCq (exponentVecOfEA S L Cq eA) hMf
    ((levelZeroRules S.extendedTower (fun d => {exponentOfEA S L Cq eA d / 2}) g0).union Qm) (RequirementRules.union_isAdmissible hQ0 hQm)
  set M : ℝ := exponentOfEA S L Cq eA c.dataPairs with hMdef
  have hMv : exponentVecOfEA S L Cq eA c.dataPairs = fun i : Fin S.dim => if (i : ℕ) < S.numRoots then 2 * M else M := rfl
  have hMvΓ : ∀ i, exponentVecOfEA S L Cq eA c.dataPairs i ∈ divisibleValueGroup S.residueField := fun i => (hMf c.dataPairs i).1
  obtain ⟨-, -, -, hL5, -, -, -, ht5, -, -, ⟨hEC, hECT, -, -, ht8q⟩, -⟩ := id hR
  have hlist := (gradedTowerChartCondAAndLocIndEtale S hSG L hL Cq hCq c (exponentVecOfEA S L Cq eA c.dataPairs) hMvΓ hR).1
  have hCT : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hECT.1
  obtain ⟨hf0, hg0⟩ := levelZeroRules_meets (RequirementRules.meets_union_left hmeet)
  have hmono' := hmono c (RequirementRules.meets_union_right hmeet)
  have hR0 : ∀ e ∈ g0 c.dataPairs, S.frame.valuePow e ∈ c.stageRing 0 := fun e he => (hg0 e he).1
  have hMl0 : exponentVecOfEA S L Cq eA c.dataPairs l0 = M := by
    show (if (l0 : ℕ) < S.numRoots then 2 * M else M) = M
    rw [if_neg (by omega)]
  have hChart : TowerChartHypotheses S X fpc aij Bco eli elll L.scaleConstant L.minScale Cq c M
      (fun i : Fin S.dim => if (i : ℕ) < S.numRoots then 2 * M else M) := by
    refine ⟨hc, hCq, hL5, hCΓ, hC0, hM0Γ, hM00, hMΓ _, (hMge _).1, hEC.1, hECT.1, ?_, ?_, hEC.2, hECT.2, ?_,
      fun p => (ht8q p).2.1.2, fun i => ⟨(ht5 i).2.1.1, (ht5 i).2.1.2, (ht5 i).2.2.2⟩, ?_⟩
    · rw [← hMl0]; exact (ht5 l0).2.1.1
    · exact hf0 _ (Finset.mem_singleton_self _)
    · exact hR0 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
    · intro h hh
      exact hlist (Set.mem_union_right _ ⟨h, hsc h hh, rfl⟩)
  have hstat : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l ≠ 0 →
      c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (Statement.derivParamResidue S X l)) (Statement.derivParamResidue S X l) ∧
        S.frame.valuePow (addValReal (Statement.derivParamResidue S X l) - (Statement.minParamResidueValuation S X).toReal) ∈ c.stageRing 0 := by
    intro l hl hz
    have hli : l ∈ idx := by simp [hidx, hl, hz]
    refine ⟨hmono' _ (Finset.mem_image_of_mem _ hli), ?_⟩
    rw [heA]
    by_cases hlt : eA < addValReal (Statement.derivParamResidue S X l)
    · exact hR0 _ (by
        simp only [g0, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inr ⟨l, ⟨hli, hlt⟩, rfl⟩)
    · have heq : addValReal (Statement.derivParamResidue S X l) = eA := le_antisymm (not_lt.1 hlt) (hmin' l hl hz)
      rw [heq, sub_self, Curves.Local.Derivations.xpow_zero hF]; exact Subalgebra.one_mem _
  have hgt : (Statement.minParamResidueValuation S X).toReal + L.scaleConstant + S.centreBound Cq c.dataPairs < M := by rw [heA]; exact hMgt _ hCT
  have hx : S.frame.valuePow (M - (Statement.minParamResidueValuation S X).toReal - L.scaleConstant - S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 := by
    rw [heA]; exact hR0 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_pos hCT]; exact Finset.mem_singleton_self _)))
  obtain ⟨hlat, hlam, hunit⟩ := unitChart_of_notTangent_overGivenChart S hSG X hX fpc aij Bco eli elll hE L.scaleConstant L.minScale Cq c M
    hA hChart hstat (hMge _).2.2 hgt hx
  refine ⟨c, exponentVecOfEA S L Cq eA c.dataPairs, hMvΓ, hR, ⟨mp, hmp, ζ, hζ, hprim⟩, (Statement.minParamResidueValuation S X).toReal - M, hlat, hlam, l0,
    hl0'.1, ?_⟩
  rw [neg_sub]
  exact hunit l0 hl0'.1 hl0'.2 heA.symm

end Main

end Foliation.AllRanks.Local.LieAlgebroid
