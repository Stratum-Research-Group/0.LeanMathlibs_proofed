import Foliation.AllRanks.Local.RuleLists.ChartRuleDefinitions

universe u

namespace Foliation.AllRanks.Local.RuleLists

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.BoundedCase Curves.Local.Uniformization GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section Generic

variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem abs_mem_Lat {c : TowerChart F T} {x : ℝ} (hx : x ∈ c.lattice) : |x| ∈ c.lattice := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · exact neg_mem hx

theorem conj_sub_monoUnit_of_meets_conjugateDifferenceRules (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (hm : (conjugateDifferenceRules F T).SatisfiedBy c) :
    ∀ p : T.Index, ∀ a' ∈ Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T p.1) (c.center p), ∀ a'' ∈ Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T p.1) (c.center p), a' ≠ a'' →
      c.IsMonomialTimesUnit p.1 (addValReal (a' - a'')) (a' - a'') ∧ addValReal (a' - a'') - c.radius p ∈ c.lattice ∧
      F.valuePow |addValReal (a' - a'') - c.radius p| ∈ c.stageRing 0 := by
  classical
  have hF := hstd.2
  intro p a' ha' a'' ha'' hne
  have haL : c.center p ∈ T.stageField F p.1 := (hc.isBlockData p.1 p.2).1
  have hρ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1
  have hpair : (p, a', a'') ∈ conjugatePairsOfCentres F T p.1 c.dataPairs := mem_conjugatePairsOfCentres.2 ⟨rfl, haL, hρ, ha', ha'', hne⟩
  obtain ⟨h1, h2, h3, -⟩ := hm p.1 (le_of_lt p.1.isLt)
  have hsub : a' - a'' ≠ 0 := sub_ne_zero.2 hne
  have hReq : ∀ x ∈ monomialUnitWitnesses F (a' - a''), x ∈ c.stageRing p.1 := fun x hx =>
    h1 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(p, a', a''), hpair, hx⟩))
  have hE1 : addValReal (a' - a'') ∈ c.lattice :=
    h2 _ (Finset.mem_biUnion.2 ⟨(p, a', a''), hpair, Finset.mem_insert_self _ _⟩)
  have hE2 : addValReal (a' - a'') - c.radius p ∈ c.lattice :=
    h2 _ (Finset.mem_biUnion.2 ⟨(p, a', a''), hpair, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have hEp1 : ∀ e ∈ absNonzeroExp (addValReal (a' - a'')), F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := fun e he =>
    h3 e (Finset.mem_biUnion.2 ⟨(p, a', a''), hpair, Finset.mem_union_left _ he⟩)
  have hEp2 : ∀ e ∈ absNonzeroExp (addValReal (a' - a'') - c.radius p), F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := fun e he =>
    h3 e (Finset.mem_biUnion.2 ⟨(p, a', a''), hpair, Finset.mem_union_right _ he⟩)
  exact ⟨⟨hsub, hE1, hReq _ (mem_monomialUnitWitnesses.2 (Or.inl rfl)), hReq _ (mem_monomialUnitWitnesses.2 (Or.inr rfl)),
    xpow_abs_mem_of_forall_absNonzeroExp hF hEp1⟩, hE2, xpow_abs_mem_of_forall_absNonzeroExp hF hEp2⟩

theorem conj_mem_Rx_of_meets_conjugateRootRules (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (hm : (conjugateRootRules F T).SatisfiedBy c) :
    ∀ p : T.Index, ∀ a' ∈ Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T p.1) (c.center p), a' ∈ c.ringLocalizedMonomial p.1 := by
  classical
  have hF := hstd.2
  intro p a' ha'
  have haL : c.center p ∈ T.stageField F p.1 := (hc.isBlockData p.1 p.2).1
  have hpa : (p, a') ∈ conjugatesOfCentres F T p.1 c.dataPairs := mem_conjugatesOfCentres.2 ⟨rfl, haL, ha'⟩
  obtain ⟨h1, h2, -, -⟩ := hm p.1 (le_of_lt p.1.isLt)
  have hR : F.valuePow (rootDenominatorExponent a') * a' ∈ c.stageRing p.1 :=
    h1 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, a'), hpa, rfl⟩))
  have hL : rootDenominatorExponent a' ∈ c.lattice := h2 _ (Finset.mem_image.2 ⟨(p, a'), hpa, rfl⟩)
  exact TowerChart.mem_Rx_of_xpow_mul_mem_R hF c hc.isBaseChart hL hR

end Generic

variable {S : StrictHenselianSetting k Ω E}

theorem xpow_Cq_mul_derivationToFun_mem_normLeOneIn (hS : S.IsStandardRings) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {a : Ω} {j : ℕ} (ha : a ∈ S.extendedTower.stageField S.frame j)
    (p' : S.CoordIndex) : S.frame.valuePow (Cq a) * derivationToFun (S.coordDerivation p') a ∈ normLeOneIn (S.extendedTower.stageField S.frame j) := by
  have hF := hS.frame_standard.2
  haveI := hS.charZero
  have hτ := (CoordinateDerivation.mem_stableSubfield.1 (CoordinateDerivation.mem_stableSubfield_towerField hF (CodimOne.CurvesInputs.isTower_of_isStdRg hS) (S.coordDerivation p')
    (CodimOne.CurvesInputs.coordDerivation_isDualCoordinateDerivation hS p') j a ha)).2.2
  have hx : S.frame.valuePow (Cq a) ∈ S.extendedTower.stageField S.frame j :=
    BlockTower.L_mono S.extendedTower S.frame (Nat.zero_le j) (xpow_mem_frameFieldAlgClosure hF (hCq a).1)
  refine ⟨mul_mem hx hτ, ?_⟩
  rw [norm_mul, Curves.Local.Uniformization.norm_xpow hF (hCq a).1]
  by_cases h0 : derivationToFun (S.coordDerivation p') a = 0
  · rw [h0, norm_zero, mul_zero]; exact zero_le_one
  · rw [Curves.Local.Uniformization.norm_eq_exp_neg_addValReal h0, ← Real.exp_add, Real.exp_le_one_iff]
    have := (hCq a).2.2 p' h0
    linarith

theorem derivationToFun_mem_dynamicRequiredElements {L : TowerChartList S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) (p' : S.CoordIndex)
    (h : S.frame.valuePow (Cq (c.center p)) * derivationToFun (S.coordDerivation p') (c.center p) ∈ normLeOneIn (S.extendedTower.stageField S.frame p.1.val)) :
    S.frame.valuePow (Cq (c.center p)) * derivationToFun (S.coordDerivation p') (c.center p) ∈ dynamicRequiredElements L Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicRequiredElements
  refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(p, p'), ?_, ?_⟩, h⟩)
  · exact Finset.mem_product.2 ⟨mem_levelIndices.2 rfl, Finset.mem_univ _⟩
  · simp only [restrictToLevel_dat]

theorem monomialUnitWitnesses_mem_dynamicRequiredElements {L : TowerChartList S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) {x : Ω}
    (h : x ∈ monomialUnitWitnesses S.frame (L.towerDenominator p (c.center p))) : x ∈ dynamicRequiredElements L Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicRequiredElements
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, mem_levelIndices.2 rfl, ?_⟩)
  simp only [restrictToLevel_dat]; exact h

theorem addValReal_Dn_mem_dynamicExponents {L : TowerChartList S} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) :
    addValReal (L.towerDenominator p (c.center p)) ∈ dynamicExponents L p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicExponents
  exact Finset.mem_image.2 ⟨p, mem_levelIndices.2 rfl, by simp only [restrictToLevel_dat]⟩

theorem absNonzeroExp_Cq_mem_dynamicAbsExponents {L : TowerChartList S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) {e : ℝ}
    (h : e ∈ absNonzeroExp (Cq (c.center p))) : e ∈ dynamicAbsExponents L Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicAbsExponents
  refine Finset.mem_biUnion.2 ⟨p, mem_levelIndices.2 rfl, ?_⟩
  simp only [restrictToLevel_dat]; exact Finset.mem_union_left _ h

theorem absNonzeroExp_addValReal_Dn_mem_dynamicAbsExponents {L : TowerChartList S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) {e : ℝ}
    (h : e ∈ absNonzeroExp (addValReal (L.towerDenominator p (c.center p)))) : e ∈ dynamicAbsExponents L Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicAbsExponents
  refine Finset.mem_biUnion.2 ⟨p, mem_levelIndices.2 rfl, ?_⟩
  simp only [restrictToLevel_dat]; exact Finset.mem_union_right _ h

theorem rhoMinusOfData_mem_divisibleValueGroup {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : rhoMinusOfData S c.dataPairs ∈ divisibleValueGroup S.residueField := by
  unfold rhoMinusOfData
  have hf : ∀ p : S.extendedTower.Index, -(c.dataPairs p).2 ∈ divisibleValueGroup S.residueField := fun p => neg_mem (hc.isBlockData p.1 p.2).2.1
  rcases isEmpty_or_nonempty S.extendedTower.Index with hE | hE
  · rw [Real.iSup_of_isEmpty, max_self]; exact zero_mem _
  · obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : S.extendedTower.Index => -(c.dataPairs p).2)
    rw [← hp]
    rcases le_total 0 (-(c.dataPairs p).2) with h | h
    · rw [max_eq_right h]; exact hf p
    · rw [max_eq_left h]; exact zero_mem _

theorem neg_rho_le_rhoMinusOfData (c : TowerChart S.frame S.extendedTower) (q : S.extendedTower.Index) : -(c.radius q) ≤ rhoMinusOfData S c.dataPairs :=
  le_max_of_le_right (le_ciSup (f := fun p : S.extendedTower.Index => -(c.dataPairs p).2) (Set.finite_range _).bddAbove q)

theorem isChartExponent_of_meets_levelZeroRules (hS : S.IsStandardRings) {L : TowerChartList S} {Cq : Ω → ℝ} {Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ}
    {c : TowerChart S.frame S.extendedTower} (hm : (levelZeroRules L Cq Mf).SatisfiedBy c) {N : ℝ} (hN : N ∈ levelZeroExponents L Cq Mf c.dataPairs)
    (hG : N ∈ divisibleValueGroup S.residueField) (h0 : 0 ≤ N) : IsChartExponent S c N := by
  classical
  have hF := hS.frame_standard.2
  obtain ⟨-, h2, h3, -⟩ := hm 0 (Nat.zero_le _)
  have hE : (levelZeroRules L Cq Mf).latticeExps 0 c.dataPairs = (levelZeroExponents L Cq Mf c.dataPairs).filter (· ∈ divisibleValueGroup S.residueField) := by
    simp only [levelZeroRules]; exact if_pos trivial
  have hEp : (levelZeroRules L Cq Mf).maxIdealExps 0 c.dataPairs =
      (levelZeroExponents L Cq Mf c.dataPairs).filter (fun N => N ∈ divisibleValueGroup S.residueField ∧ 0 < N) := by
    simp only [levelZeroRules]; exact if_pos trivial
  rw [hE] at h2
  rw [hEp] at h3
  refine ⟨h2 N (Finset.mem_filter.2 ⟨hN, hG⟩), ?_⟩
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, Curves.Local.Derivations.xpow_zero hF]; exact (c.stageRing 0).one_mem
  · exact (h3 N (Finset.mem_filter.2 ⟨hN, hG, h0⟩)).1

theorem ev_mem_evalMonPlus (hS : S.IsStandardRings) {L : TowerChartList S} (hL : L.IsValid) {s : E} (hs : s ∈ L.monomialsPlus) :
    S.residueEval s ∈ evalMonPlus L ∧ S.residueEval s ≠ 0 := by
  classical
  have hA : MemRingOutsidePrime S s := by
    rcases hs with (hs | hs) | ⟨i, rfl⟩
    · exact hL.monomials_mem s hs
    · exact hL.coordNumDen_spec.1 s hs
    · exact (hL.paramIntegralityFactor_spec i).1
  have h0 := ev_ne_zero_of_memRingOutsidePrime hS hA
  refine ⟨?_, h0⟩
  unfold evalMonPlus
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨s, mem_monPlusFinset.2 hs, rfl⟩, h0,
    hS.residueEval_mem s (mem_Osh_of_memRingOutsidePrime hS hA)⟩

theorem meetsTowerChartRules_of_meets_staticDynamicConjugateRules_levelZeroRules (hS : S.IsStandardRings) {L : TowerChartList S} (hL : L.IsValid) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq)
    {Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ}
    (hMf : ∀ d i, Mf d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ Mf d i ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ Mf d i)
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (hmU : (staticDynamicConjugateRules L Cq).SatisfiedBy c) (hm0 : (levelZeroRules L Cq Mf).SatisfiedBy c) :
    MeetsTowerChartRules S L Cq c (Mf c.dataPairs) := by
  classical
  have hF := hS.frame_standard.2
  unfold staticDynamicConjugateRules at hmU
  obtain ⟨hm1, hm2⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hmU
  obtain ⟨hst, hdy⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hm1
  obtain ⟨hpr, hro⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hm2
  obtain ⟨hmono, hd2⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hst
  have hmonoU := monoUnit_of_monomialUnitRequirements_satisfiedBy hS.frame_standard (valueGroupAndRankBounds_of_toIsStandardRings hS) (fun φ hφ => by
    unfold evalMonPlus at hφ; exact (Finset.mem_filter.1 hφ).2.1) hmono
  have hCT := CodimOne.CurvesInputs.CT_mem_divisibleValueGroup hCq hc
  have hCG := hL.scaleConstant_spec.1
  have hC0 := hL.scaleConstant_spec.2.1
  have hM0G := hL.minScale_spec.1
  have hM00 := hL.minScale_spec.2.1
  have hg1G : realValuation S L.positiveMonomial ∈ divisibleValueGroup S.residueField := (hL.positiveValues_spec _ hL.positiveMonomial_spec.2.2.2).1
  have hg10 : 0 < realValuation S L.positiveMonomial := hL.positiveMonomial_spec.2.2.1
  have hrho : ∀ p, c.radius p ∈ divisibleValueGroup S.residueField := fun p => (hc.isBlockData p.1 p.2).2.1
  have hrm := rhoMinusOfData_mem_divisibleValueGroup hc
  have hrm0 : 0 ≤ rhoMinusOfData S c.dataPairs := le_max_left _ _
  have hMx : (0 : ℝ) < L.monomialValuationBound := by exact_mod_cast hL.monomialValuationBound_spec.1
  have hep : ∀ N ∈ levelZeroExponents L Cq Mf c.dataPairs, N ∈ divisibleValueGroup S.residueField → 0 ≤ N → IsChartExponent S c N :=
    fun N hN hG h0 => isChartExponent_of_meets_levelZeroRules hS hm0 hN hG h0
  have hxj : ∀ j, |addValReal (S.frame.valueCoord j)| / L.monomialValuationBound ∈ divisibleValueGroup S.residueField := fun j => by
    have := ratCast_mul_mem_divisibleValueGroup (Curves.Local.Uniformization.abs_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup_of_toIsStandardRings hS (S.frame.valueCoord j))) ((1 : ℚ) / L.monomialValuationBound)
    push_cast at this
    rw [div_eq_mul_inv, mul_comm]; simpa using this
  refine ⟨hc, (generatorRequirements_satisfiedBy_iff c L.requiredConstants).1 hd2, fun s hs => ?_, fun p => ⟨fun p' => ?_, ?_⟩, fun p => ⟨?_, ?_⟩,
    fun p a' ha' a'' ha'' hne => ?_, hM00, fun i => ⟨(hMf _ i).2.1, ?_, ?_⟩, fun j => ?_, fun γ hγ => ?_,
    ⟨?_, ?_, ?_, ?_, fun q => ⟨?_, ?_, ?_⟩⟩, fun i => ⟨(hMf _ i).2.2, ?_⟩⟩
  ·
    obtain ⟨hφ, -⟩ := ev_mem_evalMonPlus hS hL hs
    exact hmonoU _ hφ
  ·
    have haL : c.center p ∈ S.extendedTower.stageField S.frame p.1.val := (hc.isBlockData p.1 p.2).1
    exact (hdy p.1.val (le_of_lt p.1.isLt)).1 (Finset.mem_coe.2 (derivationToFun_mem_dynamicRequiredElements c p p' (xpow_Cq_mul_derivationToFun_mem_normLeOneIn hS hCq haL p')))
  · have := xpow_abs_mem_of_forall_absNonzeroExp hF (c := c) (γ := Cq (c.center p))
      (fun e he => (hdy p.1.val (le_of_lt p.1.isLt)).2.2.1 e (absNonzeroExp_Cq_mem_dynamicAbsExponents c p he))
    rwa [abs_of_nonneg (hCq _).2.1] at this
  ·
    have hj := hdy p.1.val (le_of_lt p.1.isLt)
    have hreq : ∀ x ∈ monomialUnitWitnesses S.frame (L.towerDenominator p (c.center p)), x ∈ c.stageRing p.1.val := fun x hx =>
      hj.1 (Finset.mem_coe.2 (monomialUnitWitnesses_mem_dynamicRequiredElements c p hx))
    exact ⟨(hL.towerDenominator_spec p _).2.1, hj.2.1 _ (addValReal_Dn_mem_dynamicExponents c p), hreq _ (mem_monomialUnitWitnesses.2 (Or.inl rfl)),
      hreq _ (mem_monomialUnitWitnesses.2 (Or.inr rfl)), xpow_abs_mem_of_forall_absNonzeroExp hF fun e he => hj.2.2.1 e (absNonzeroExp_addValReal_Dn_mem_dynamicAbsExponents c p he)⟩
  ·
    intro a' ha'
    exact conj_mem_Rx_of_meets_conjugateRootRules hS.frame_standard hc hro p a' (mem_conjugates_of_mem_conjugates ha')
  ·
    obtain ⟨h1, h2, h3⟩ := conj_sub_monoUnit_of_meets_conjugateDifferenceRules hS.frame_standard (valueGroupAndRankBounds_of_toIsStandardRings hS) hc hpr p a' (mem_conjugates_of_mem_conjugates ha') a'' (mem_conjugates_of_mem_conjugates ha'') hne
    exact ⟨h1, abs_mem_Lat h2, h3⟩
  ·
    refine hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨i, rfl⟩))))))))) (hMf _ i).1 ?_
    linarith [(hMf c.dataPairs i).2.1]
  · refine hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))))) (sub_mem (hMf _ i).1 hM0G) ?_
    linarith [(hMf c.dataPairs i).2.1]
  ·
    exact hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))))) (hxj j) (div_nonneg (abs_nonneg _) hMx.le)
  · refine hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨γ, hγ, rfl⟩)))))) (sub_mem (hL.positiveValues_spec γ hγ).1 (sum_mem fun j _ => hxj j)) ?_
    rw [← Finset.sum_div, sub_nonneg, div_le_iff₀ hMx, mul_comm]
    exact (hL.monomialValuationBound_spec.2 γ hγ).le
  ·
    exact hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial)))))) hCG hC0
  · exact hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl trivial))))))) hCT (CT_nonneg Cq c.dataPairs)
  · rw [rhoNegPart_eq_rhoMinusOfData]; exact hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))) hrm hrm0
  · rw [sumCentreBoundsAddRhoNegPart_eq_cOmOfData]
    refine hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr trivial)))))))) (add_mem (sum_mem fun q _ => (hCq _).1) hrm) ?_
    exact add_nonneg (Finset.sum_nonneg fun q _ => (hCq _).2.1) hrm0
  · refine hep _ ?_ (hCq _).1 (hCq _).2.1
    simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨q, rfl⟩)))
  · refine hep _ ?_ (sub_mem (sub_mem hCT (hrho q)) (hCq _).1) ?_
    · simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨q, rfl⟩))
    · linarith [rho_add_le_CT Cq c q]
  · rw [rhoNegPart_eq_rhoMinusOfData]
    refine hep _ ?_ (add_mem hrm (hrho q)) ?_
    · simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨q, rfl⟩)
    · linarith [neg_rho_le_rhoMinusOfData c q]
  ·
    refine hep _ (by simp only [levelZeroExponents, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr ⟨i, rfl⟩) (sub_mem (sub_mem (hMf _ i).1 hCG) hg1G) ?_
    linarith [(hMf c.dataPairs i).2.2]

theorem exists_rules_forcing_meetsTowerChartRules : TowerChartRulesExist (k := k) (Ω := Ω) (E := E) := by
  intro S hSG L hL Cq hCq
  have hS := hSG.toIsStandardRings
  refine ⟨toChartRules (staticDynamicConjugateRules L Cq), toChartRules_isAdmissible (staticDynamicConjugateRules_valid hS hL hCq), fun Mf hMf =>
    ⟨toChartRules (levelZeroRules L Cq Mf), toChartRules_isAdmissible (levelZeroRules_valid L Cq Mf), isSupportedAtLevelZero_levelZeroRules L Cq Mf, fun c hc hmU hm0 => ?_⟩⟩
  exact meetsTowerChartRules_of_meets_staticDynamicConjugateRules_levelZeroRules hS hL hCq hMf hc (satisfiedBy_of_toChartRules_meets hmU) (satisfiedBy_of_toChartRules_meets hm0)

end Foliation.AllRanks.Local.RuleLists
