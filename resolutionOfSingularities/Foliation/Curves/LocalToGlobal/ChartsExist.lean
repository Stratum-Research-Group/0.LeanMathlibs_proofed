import Foliation.Curves.LocalToGlobal.SettingChartRequirements

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase Local.Uniformization

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

section Kap
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem exists_isResidueFieldEnlargement_rootsOfUnity_mem {c : TowerChart F T} (hc : c.IsTowerChart) (n : ℕ) (hn : 0 < n) :
    ∃ kap2 : IntermediateField k Ω, IsResidueFieldEnlargement c kap2 ∧ ∀ ζ : Ω, ζ ^ n = 1 → ζ ∈ kap2 := by
  classical
  obtain ⟨S, hS⟩ := hc.isBaseChart.residueField_fg
  let μ : Finset Ω := (Polynomial.nthRoots n (1 : Ω)).toFinset
  have hμ : ∀ ζ : Ω, ζ ∈ μ ↔ ζ ^ n = 1 := fun ζ => by
    simp only [μ, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
  refine ⟨IntermediateField.adjoin k (Set.range F.residueCoord ∪ ↑(S ∪ μ)), ⟨?_, ?_, ⟨S ∪ μ, rfl⟩⟩, ?_⟩
  · rw [hS]
    refine IntermediateField.adjoin_le_iff.2 fun v hv => IntermediateField.subset_adjoin _ _ ?_
    rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ h))
  · rw [IntermediateField.adjoin_le_iff]
    rintro v (⟨j, rfl⟩ | hv)
    · have : F.residueCoord j ∈ c.residueField := by
        rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
      exact hc.isBaseChart.residueField_le this
    · rcases Finset.mem_union.1 hv with hv | hv
      · have : v ∈ c.residueField := by
          rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inr hv)
        exact hc.isBaseChart.residueField_le this
      · have hv1 : v ^ n = 1 := (hμ v).1 hv
        have hint : IsIntegral k v :=
          ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hv1]⟩
        show v ∈ relAlgClosure (IntermediateField.adjoin k (Set.range F.residueCoord))
        rw [mem_relAlgClosure_iff]
        exact hint.tower_top
  · intro ζ hζ
    exact IntermediateField.subset_adjoin _ _ (Or.inr (Finset.mem_coe.2 (Finset.mem_union_right _ ((hμ ζ).2 hζ))))

end Kap

theorem coordLatticeIndex_pos_of_isStandard (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : 0 < S.latticeIndex c := by
  have hne : coordLatticeIndex c ∈ {N : ℕ | 0 < N ∧ ∀ γ ∈ c.lattice,
      (N : ℝ) * γ ∈ AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j))} := by
    refine ⟨coordLatticeIndex_pos hS.frame_standard hc, fun γ hγ => ?_⟩
    have := coordLatticeIndex_smul_mem_coordValueSubgroup hS.frame_standard hc hγ
    rw [zsmul_eq_mul, Int.cast_natCast] at this
    exact this
  exact (Nat.sInf_mem ⟨_, hne⟩).1

theorem chartMeetsRequirements_chartWithResidueField {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    {kap2 : IntermediateField k Ω} (hk : IsResidueFieldEnlargement c kap2) (h : S.ChartMeetsRequirements Ch Cq c s0 M γT) :
    S.ChartMeetsRequirements Ch Cq (chartWithResidueField c kap2) s0 M γT := by
  obtain ⟨hc, hS0, hmon, hdyn, hd1, hdn, hlat, hep⟩ := h
  have hR := ring_le_chartWithResidueField_of_kap_le (c := c) hk.kap_le
  refine ⟨isChart_chartWithResidueField hc hk, fun x hx => hR _ (hS0 hx),
    fun h hm h0 => isMonomialTimesUnit_chartWithResidueField hk.kap_le (hmon h hm h0),
    fun p => ⟨fun p' => hR _ ((hdyn p).1 p'), hR _ (hdyn p).2⟩, fun p a' ha hne => ?_,
    fun p => isMonomialTimesUnit_chartWithResidueField hk.kap_le (hdn p), hlat, fun N hN => hR 0 (hep N hN)⟩
  obtain ⟨h1, h2, h3⟩ := hd1 p a' ha hne
  exact ⟨isMonomialTimesUnit_chartWithResidueField hk.kap_le h1, h2, hR 0 h3⟩

theorem hasGoodResidueDerivation_chartWithResidueField (hS : S.IsStandard) (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) (hL10 : ChartDerivationLatticeBasis S.residueField S.frame)
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {kap2 : IntermediateField k Ω} (hk : IsResidueFieldEnlargement c kap2)
    {γT : ℝ} (h : S.HasGoodResidueDerivation c γT) : S.HasGoodResidueDerivation (chartWithResidueField c kap2) γT := by
  have hT := ChartDerivationExponent.isTower_T' hS
  obtain ⟨γC, h1, h2, h3, θ, hθ, hV, hG⟩ := h
  exact ⟨γC, h1, h2, h3, θ, hθ, lam_subset_chartWithResidueField hL10 hT hc hk hV,
    (good_iff_good_chartWithResidueField hS.frame_standard hL7 hL10 hT hc hk hV).1 hG⟩

theorem mem_monomialUnitList {Ch : ExpansionChoices S} {φ : Ω} (h : φ ∈ monomialUnitList Ch) : φ ≠ 0 ∧ φ ∈ algClosureInCompletion S.residueField := by
  classical
  unfold monomialUnitList at h
  exact (Finset.mem_filter.1 h).2

theorem xpow_mul_derivationToFun_mem_normLeOneIn (hS : S.IsStandard) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {a : Ω} {j : ℕ} (ha : a ∈ S.extendedTower.stageField S.frame j)
    (p' : S.CoordIndex) : S.frame.valuePow (Cq a) * derivationToFun (S.coordDerivation p') a ∈ normLeOneIn (S.extendedTower.stageField S.frame j) := by
  have hF := hS.frame_standard.2
  haveI := hS.charZero
  have hτ := (CoordinateDerivation.mem_stableSubfield.1 (CoordinateDerivation.mem_stableSubfield_towerField hF (ChartDerivationExponent.isTower_T' hS) (S.coordDerivation p')
    (ChartDerivationExponent.coordDerivation_isDualCoordinateDerivation hS p') j a ha)).2.2
  have hx : S.frame.valuePow (Cq a) ∈ S.extendedTower.stageField S.frame j :=
    BlockTower.L_mono S.extendedTower S.frame (Nat.zero_le j) (xpow_mem_frameFieldAlgClosure hF (hCq a).1)
  refine ⟨mul_mem hx hτ, ?_⟩
  rw [norm_mul, Local.Uniformization.norm_xpow hF (hCq a).1]
  by_cases h0 : derivationToFun (S.coordDerivation p') a = 0
  · rw [h0, norm_zero, mul_zero]; exact zero_le_one
  · rw [Local.Uniformization.norm_eq_exp_neg_addValReal h0, ← Real.exp_add, Real.exp_le_one_iff]
    have := (hCq a).2.2 p' h0
    linarith

theorem restrictToLevel_dat (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) : restrictToLevel p.1.val c.dataPairs p = (c.center p, c.radius p) := if_pos rfl

theorem xpow_mul_derivationToFun_mem_dynamicRingElems {Ch : ExpansionChoices S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) (p' : S.CoordIndex)
    (h : S.frame.valuePow (Cq (c.center p)) * derivationToFun (S.coordDerivation p') (c.center p) ∈ normLeOneIn (S.extendedTower.stageField S.frame p.1.val)) :
    S.frame.valuePow (Cq (c.center p)) * derivationToFun (S.coordDerivation p') (c.center p) ∈ dynamicRingElems Ch Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicRingElems
  refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(p, p'), ?_, ?_⟩, h⟩)
  · exact Finset.mem_product.2 ⟨mem_levelIndices.2 rfl, Finset.mem_univ _⟩
  · simp only [restrictToLevel_dat]

theorem mem_dynamicRingElems_of_mem_monomialUnitWitnesses {Ch : ExpansionChoices S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) {x : Ω}
    (h : x ∈ monomialUnitWitnesses S.frame (Ch.towerDenominator p (c.center p))) : x ∈ dynamicRingElems Ch Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicRingElems
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, mem_levelIndices.2 rfl, ?_⟩)
  simp only [restrictToLevel_dat]; exact h

theorem addValReal_Dn_mem_dynamicLatticeExps {Ch : ExpansionChoices S} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) :
    addValReal (Ch.towerDenominator p (c.center p)) ∈ dynamicLatticeExps Ch p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicLatticeExps
  exact Finset.mem_image.2 ⟨p, mem_levelIndices.2 rfl, by simp only [restrictToLevel_dat]⟩

theorem mem_dynamicMaxIdealExps_of_mem_absNonzeroExp_Cq {Ch : ExpansionChoices S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) {e : ℝ}
    (h : e ∈ absNonzeroExp (Cq (c.center p))) : e ∈ dynamicMaxIdealExps Ch Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicMaxIdealExps
  refine Finset.mem_biUnion.2 ⟨p, mem_levelIndices.2 rfl, ?_⟩
  simp only [restrictToLevel_dat]; exact Finset.mem_union_left _ h

theorem mem_dynamicMaxIdealExps_of_mem_absNonzeroExp_Dn {Ch : ExpansionChoices S} {Cq : Ω → ℝ} (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) {e : ℝ}
    (h : e ∈ absNonzeroExp (addValReal (Ch.towerDenominator p (c.center p)))) : e ∈ dynamicMaxIdealExps Ch Cq p.1.val (restrictToLevel p.1.val c.dataPairs) := by
  classical
  unfold dynamicMaxIdealExps
  refine Finset.mem_biUnion.2 ⟨p, mem_levelIndices.2 rfl, ?_⟩
  simp only [restrictToLevel_dat]; exact Finset.mem_union_right _ h

theorem mem_conjugates_of_mem_conjugates {F : IntermediateField k Ω} {a a' : Ω} (h : a' ∈ StrictHenselianSetting.conjugates F a) : a' ∈ conjugates F a := by
  classical
  unfold StrictHenselianSetting.conjugates at h
  unfold conjugates
  rw [Polynomial.rootSet_def, Finset.mem_coe] at h
  unfold Polynomial.aroots at h
  convert h using 2

theorem chartMeetsRequirements_of_settingRequirements_satisfiedBy (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) (hD6 : ResidueDerivationExtension S Ch) {Cq : Ω → ℝ}
    (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField)
    (hm : (settingRequirements Ch Cq γ).SatisfiedBy c) :
    S.ChartMeetsRequirements Ch Cq c (sZero S γ) (mBound S Ch Cq c.dataPairs γ) (gammaAddValAStar S γ) := by
  classical
  have hF := hS.frame_standard.2
  have hT := ChartDerivationExponent.isTower_T' hS
  unfold settingRequirements at hm
  obtain ⟨hm1, hm2⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hm
  obtain ⟨hst, hd1⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hm1
  obtain ⟨hdy, hl0⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hm2
  obtain ⟨hmono, hd2⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hst
  have hmonoU := monoUnit_of_monomialUnitRequirements_satisfiedBy hS.frame_standard (valueGroupAndRankBounds_of_isStandard hS) (fun φ hφ => (mem_monomialUnitList hφ).1) hmono
  have hCT := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc

  have hl00 := hl0 0 (Nat.zero_le _)
  have hlat : ∀ x ∈ divisibleValueGroup S.residueField, x ∈ ({Ch.scaleConstant, S.centreBound Cq c.dataPairs, Ch.minScale, mBound S Ch Cq c.dataPairs γ, sZero S γ, gammaAddValAStar S γ, 1} :
      Finset ℝ) → x ∈ c.lattice := by
    intro x hxG hx
    refine hl00.2.1 x ?_
    simp only [levelZeroRequirements, if_pos rfl]
    unfold latticeExpList
    exact Finset.mem_filter.2 ⟨hx, hxG⟩
  have hMG := mBound_mem_divisibleValueGroup hS hCh hD6 hCT hγ
  have hsG := (sZero_mem_divisibleValueGroup_and_cases hS hD6 hγ).1
  refine ⟨hc, (generatorRequirements_satisfiedBy_iff c Ch.requiredConstants).1 hd2, fun h hh h0 => hmonoU h (mem_monomialUnitList_of_mem_monomialUnitList hS hCh hh h0),
    fun p => ⟨fun p' => ?_, ?_⟩, fun p a' ha hne => ?_, fun p => ?_, ?_, fun N hN => ?_⟩
  ·
    have haL : c.center p ∈ S.extendedTower.stageField S.frame p.1.val := (hc.isBlockData p.1 p.2).1
    exact (hdy p.1.val (le_of_lt p.1.isLt)).1 (Finset.mem_coe.2 (xpow_mul_derivationToFun_mem_dynamicRingElems c p p' (xpow_mul_derivationToFun_mem_normLeOneIn hS hCq haL p')))
  · have := xpow_abs_mem_of_forall_absNonzeroExp hF (c := c) (γ := Cq (c.center p))
      (fun e he => (hdy p.1.val (le_of_lt p.1.isLt)).2.2.1 e (mem_dynamicMaxIdealExps_of_mem_absNonzeroExp_Cq c p he))
    rwa [abs_of_nonneg (hCq _).2.1] at this
  ·
    have hρ : c.radius p ∈ divisibleValueGroup S.residueField := (hc.isBlockData p.1 p.2).2.1
    obtain ⟨h1, h2, h3⟩ := monoUnit_sub_conjugate_of_satisfiedBy hS.frame_standard (valueGroupAndRankBounds_of_isStandard hS) hT hc hd1 p a' (mem_conjugates_of_mem_conjugates ha) hne
    have hsub : c.center p - a' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hvcc : addValReal (S.frame.valuePow (-c.radius p) * (c.center p - a')) = addValReal (c.center p - a') - c.radius p := by
      rw [Local.Uniformization.addValReal_mul (hF.valuePow_ne_zero _ (neg_mem hρ)) hsub, hF.addValReal_valuePow _ (neg_mem hρ)]; ring
    rw [hvcc] at h2 h3
    exact ⟨h1, h3.2.1, h2⟩
  ·
    have hj := hdy p.1.val (le_of_lt p.1.isLt)
    have hreq : ∀ x ∈ monomialUnitWitnesses S.frame (Ch.towerDenominator p (c.center p)), x ∈ c.stageRing p.1.val := fun x hx =>
      hj.1 (Finset.mem_coe.2 (mem_dynamicRingElems_of_mem_monomialUnitWitnesses c p hx))
    exact ⟨(hCh.towerDenominator_spec p _).2.1, hj.2.1 _ (addValReal_Dn_mem_dynamicLatticeExps c p), hreq _ (mem_monomialUnitWitnesses.2 (Or.inl rfl)),
      hreq _ (mem_monomialUnitWitnesses.2 (Or.inr rfl)), xpow_abs_mem_of_forall_absNonzeroExp hF fun e he => hj.2.2.1 e (mem_dynamicMaxIdealExps_of_mem_absNonzeroExp_Dn c p he)⟩
  ·
    refine ⟨hlat _ hCh.scaleConstant_spec.1 (by simp), hlat _ hCT (by simp), hlat _ hCh.minScale_spec.1 (by simp),
      hlat _ hMG (by simp), hlat _ hsG (by simp), fun _ => hlat _ (gammaAddValAStar_mem_divisibleValueGroup hS hγ) (by simp),
      hlat _ (one_mem_divisibleValueGroup_of_choices hS hCh) (by simp)⟩
  ·
    obtain ⟨hG, h0⟩ := baseChartExponents_nonneg_mem_divisibleValueGroup hS hCh hD6 hCq hc hγ N hN
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0, Local.Derivations.xpow_zero hF]; exact (c.stageRing 0).one_mem
    · refine (hl00.2.2.1 N ?_).1
      simp only [levelZeroRequirements, if_pos rfl]
      exact Finset.mem_filter.2 ⟨mem_exponentCandidates_of_mem_baseChartExponents hN, hG, h0⟩

theorem chartsExist_of_isStandard (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hCh : Ch.IsValid) (hT1 : S.HasProvidedTower)
    (hL8 : ExistsChartWithRequirements S.residueField S.frame) (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) (hL10 : ChartDerivationLatticeBasis S.residueField S.frame) (hD6 : ResidueDerivationExtension S Ch) :
    ChartsExist S Ch := by
  classical
  have hF := hS.frame_standard.2
  have hT := ChartDerivationExponent.isTower_T' hS
  have hCq := isCentreBoundAdmissible_derivationValueBound hS
  have key : ∃ (c : TowerChart S.frame S.extendedTower) (γ : ℝ), c.IsTowerChart ∧ γ ∈ divisibleValueGroup S.residueField ∧ (settingRequirements Ch (derivationValueBound S) γ).SatisfiedBy c ∧
      (S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c (gammaAddValAStar S γ)) := by
    by_cases hB1 : S.ParamResiduesZeroAndResidueDerivationNeZero
    · obtain ⟨c, hc, γ, hγ, hγL, hm, -, θ, hθ, hgood⟩ :=
        hT1 hB1 (fun γ => toChartRules (settingRequirements Ch (derivationValueBound S) γ)) (fun γ => toChartRules_isAdmissible (settingRequirements_wellFormed hS hCh hCq γ))
          (gammaOnlyAtLevelZero_settingRequirements Ch (derivationValueBound S))
      exact ⟨c, γ, hc, hγ, satisfiedBy_of_toChartRules_meets hm, fun _ => ⟨γ, hγ, hγL, rfl, θ, hθ, hgood⟩⟩
    · have hv := settingRequirements_wellFormed hS hCh hCq 0
      obtain ⟨c, hc, -, hm⟩ := hL8 S.extendedTower hT (settingRequirements Ch (derivationValueBound S) 0).ringElems (settingRequirements Ch (derivationValueBound S) 0).latticeExps
        (settingRequirements Ch (derivationValueBound S) 0).maxIdealExps (settingRequirements Ch (derivationValueBound S) 0).residueConsts
        (fun b _ => {db | IsBlockData S.residueField (S.extendedTower.stageField S.frame b) (S.extendedTower.generator b) db})
        hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 (fun _ => fun _ _ _ => rfl) (fun _ _ _ hdb => hdb)
        (fun _ _ g0 rho0 hg0 => Local.ThickTowers.exists_fine_blockData hF (valueGroupAndRankBounds_of_isStandard hS).2.2.1 _ _ g0 rho0 hg0)
      exact ⟨c, 0, hc, zero_mem _, hm, fun h => absurd h hB1⟩
  obtain ⟨c, γ, hc, hγ, hm, hC4⟩ := key
  have hMB := chartMeetsRequirements_of_settingRequirements_satisfiedBy hS hCh hD6 hCq hc hγ hm
  have hCM := isScaleChoice_sZero_mBound hS hCh hD6 (ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc) hγ
  obtain ⟨kap2, hk, hroots⟩ := exists_isResidueFieldEnlargement_rootsOfUnity_mem hc (S.kummerDegree c) (Nat.lcm_pos hS.rootDegree_pos (coordLatticeIndex_pos_of_isStandard hS hc))
  exact ⟨derivationValueBound S, chartWithResidueField c kap2, sZero S γ, mBound S Ch (derivationValueBound S) c.dataPairs γ, gammaAddValAStar S γ, hCq, hCM,
    chartMeetsRequirements_chartWithResidueField hk hMB, fun h => hasGoodResidueDerivation_chartWithResidueField hS hL7 hL10 hc hk (hC4 h), fun ζ hζ => hroots ζ hζ⟩

theorem chartsExistClaim_of_forall_setting
    (h : ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
      [Algebra k E] (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S), S.IsStandard → Ch.IsValid →
        ExistsChartWithRequirements S.residueField S.frame ∧ ChartRingsRegularHenselisation S.residueField S.frame ∧ ChartDerivationLatticeBasis S.residueField S.frame ∧ ResidueDerivationExtension S Ch) : ChartsExistClaim.{u} := by
  intro k Ω E _ _ _ _ _ _ S Ch hS hCh hT1
  obtain ⟨h8, h7, h10, h6⟩ := h k Ω E S Ch hS hCh
  exact chartsExist_of_isStandard S Ch hS hCh hT1 h8 h7 h10 h6

end Foliation.Curves.LocalToGlobal
