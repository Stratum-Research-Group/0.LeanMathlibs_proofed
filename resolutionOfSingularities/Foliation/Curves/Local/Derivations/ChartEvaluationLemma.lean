import Foliation.Curves.Local.Derivations.CoordinateFields
import Foliation.Curves.Local.Derivations.BlockEvaluationOfLaurentMultiples

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T}

theorem frame_r_pos (hs : IsStandardFramedSetup K F) : 0 < F.valueRank := by
  obtain ⟨a, haK, ha0, ha1⟩ := hs.1.2.2.exists_norm_ne_one
  by_contra h0
  have hr : F.valueRank = 0 := by omega
  have hmem : addValReal a ∈ divisibleValueGroup K := Submodule.subset_span ⟨a, ⟨haK, ha0⟩, rfl⟩
  have := hs.2.valueCoord_span _ hmem
  have hempty : Set.range (fun i : Fin F.valueRank => addValReal (F.valueCoord i)) = ∅ := by
    rw [Set.range_eq_empty_iff]; rw [hr]; exact Fin.isEmpty'
  rw [hempty, Submodule.span_empty, Submodule.mem_bot] at this
  unfold addValReal at this
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have : Real.log ‖a‖ = 0 := by linarith
  exact ha1 (Real.eq_one_of_pos_of_log_eq_zero hp this)

theorem norm_monomialProd_lt (hs : IsStandardFramedSetup K F) (hc : c.IsTowerChart) : ‖c.monomialProd‖ < 1 := by
  have hr := frame_r_pos hs
  set i0 : Fin F.valueRank := ⟨0, hr⟩
  rw [monomialProd, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  calc ‖c.monomial i0‖ * ∏ x ∈ Finset.univ.erase i0, ‖c.monomial x‖ ≤ ‖c.monomial i0‖ * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          fun i _ => (c.norm_xp_lt hs.2 hc.isBaseChart i).le) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact c.norm_xp_lt hs.2 hc.isBaseChart i0

theorem L_le_derivationKernelField_basisDerivation_of_le (H : c.PowerSeriesEmbeddingDerivationHypotheses) (p : T.Index) {j : ℕ} (hj : j ≤ T.numBlocks) (hp : j ≤ p.1.val) :
    T.stageField F j ≤ derivationKernelField (c.basisDerivation (.inr (.inr p))) := by
  haveI := H.isStandardFramedSetup.1.1
  have hLJ : ∀ {v : Ω}, v ∈ c.stageRing T.numBlocks → v ∈ T.stageField F T.numBlocks := fun h => R_top_subset_L_top H.toPowerSeriesEmbeddingHypotheses h
  have htL : ∀ i, F.residueCoord i ∈ T.stageField F T.numBlocks := fun i =>
    T.L_mono F (Nat.zero_le _) (le_relAlgClosure _ (t_mem_frameField i))
  have hgen : c.coordField j ≤ derivationKernelField (c.basisDerivation (.inr (.inr p))) := by
    refine adjoin_le_derivationKernelField _ ?_
    rintro v ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨q, hq, rfl⟩)
    · refine ⟨htL i, ?_⟩
      have := towerParamPartialDerivFun_coord H p (Sum.inr (Sum.inl i))
      simp only [Sum.inr.injEq, reduceCtorEq, if_false] at this
      rw [towerParamPartialDerivFun, derivationToFun_of_mem (c.basisDerivation (.inr (.inr p)))
        (show c.coord (Sum.inr (Sum.inl i)) ∈ T.stageField F T.numBlocks from htL i)] at this
      exact Subtype.ext this
    · refine ⟨hLJ (c.xp_mem_R i _), ?_⟩
      have := towerParamPartialDerivFun_z H p (Sum.inl i)
      simp only [reduceCtorEq, if_false] at this
      rw [towerParamPartialDerivFun, derivationToFun_of_mem _ (show c.coords (Sum.inl i) ∈ T.stageField F T.numBlocks from hLJ (c.xp_mem_R i _))] at this
      exact Subtype.ext this
    · have hqp : q ≠ p := by rintro rfl; omega
      refine ⟨hLJ (c.u_mem_R q q.1.isLt), ?_⟩
      have := towerParamPartialDerivFun_z H p (Sum.inr q)
      simp only [Sum.inr.injEq, Ne.symm hqp, if_false] at this
      rw [towerParamPartialDerivFun, derivationToFun_of_mem _ (show c.coords (Sum.inr q) ∈ T.stageField F T.numBlocks from
        hLJ (c.u_mem_R q q.1.isLt))] at this
      exact Subtype.ext this
  have hEL : c.coordField j ≤ T.stageField F T.numBlocks := le_trans hgen (derivationKernelField_le _)
  have hcl : relAlgClosure (c.coordField j) ≤ T.stageField F T.numBlocks := by
    have := relAlgClosure_mono hEL
    rwa [(isBaseField_L H.isStandardFramedSetup.2 H.isTower T.numBlocks).1] at this
  exact le_trans (L_le_relAlgClosure_coordField H.isStandardFramedSetup H.isTower H.isChart j hj)
    (relAlgClosure_le_derivationKernelField _ hgen hcl)

theorem R_inter_L (hs : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hL5 : BlockRingHenselisationOverHenselianBase K F) (hL7 : ChartRingsRegularHenselisation K F)
    (hL10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) {j : ℕ} (hj : j ≤ T.numBlocks) :
    (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F j = c.stageRing j := by
  have H : c.TaylorExpansionHypotheses := ⟨hs, hL1, hL5, hL7, hL10, hT, hc⟩
  have hF := hs.2
  apply Set.Subset.antisymm
  · rintro h ⟨hR, hL⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hjJ
    · exact hR
    have P := H.toEvHyp.evalFromProperties j hj
    have hLJ : h ∈ T.stageField F T.numBlocks := R_top_subset_L_top H.toIotaHyp hR
    have hq := norm_monomialProd_lt hs hc
    have hsmall : ∀ N0 : ℕ, ‖h - c.evalFrom j h‖ ≤ ‖c.monomialProd‖ ^ N0 := by
      intro N0
      set N : ℝ := ∑ i, ((fun _ => N0 : Fin F.valueRank → ℕ) i : ℝ) * c.exponent i with hN
      have hNlat : N ∈ c.lattice := by
        rw [hN]
        exact AddSubgroup.sum_mem _ fun i _ => by
          rw [← nsmul_eq_mul]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
      have hxN : F.valuePow N = c.monomialProd ^ N0 := by
        rw [hN, ← BaseChart.prod_xp_pow hF hc.isBaseChart, monomialProd, Finset.prod_pow]
      have hNG : N ∈ divisibleValueGroup K := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hNlat
      have key := (chartTaylorEstimate hs hL1 hL5 hL7 hL10 T hT c hc j hjJ N hNlat ⟨h, hLJ⟩
        ⟨0, by simpa using hR⟩ (fun p hp => by
          obtain ⟨_, h0⟩ := L_le_derivationKernelField_basisDerivation_of_le H.toTaylorMapWithBasisDerivations p hj hp hL
          have : (c.basisDerivation (.inr (.inr p))) ⟨h, hLJ⟩ = 0 := h0
          rw [this]; simp)).2
      have hnorm := (R_subset_normLeOneIn hL7 hT hc le_rfl key).2
      have e : h - c.evalFrom j h = F.valuePow N * (F.valuePow (-N) * (h - c.evalFrom j h)) := by
        rw [← mul_assoc, xpow_neg hF hNG, mul_inv_cancel₀ (hF.valuePow_ne_zero N hNG), one_mul]
      rw [e, norm_mul, hxN, norm_pow]
      calc ‖c.monomialProd‖ ^ N0 * ‖F.valuePow (-N) * (h - c.evalFrom j h)‖ ≤ ‖c.monomialProd‖ ^ N0 * 1 :=
            mul_le_mul_of_nonneg_left hnorm (pow_nonneg (norm_nonneg _) _)
        _ = ‖c.monomialProd‖ ^ N0 := mul_one _
    have h0 : h - c.evalFrom j h = 0 := by
      by_contra hne
      have hpos : 0 < ‖h - c.evalFrom j h‖ := norm_pos_iff.mpr hne
      obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hpos hq
      exact absurd (hsmall N0) (not_le.mpr hN0)
    rw [sub_eq_zero] at h0
    rw [h0]; exact P.map_mem h hR
  · intro h hh
    exact ⟨c.R_mono hj hh, (R_subset_normLeOneIn hL7 hT hc hj hh).1⟩

end TowerChart

open TowerChart in

theorem chartEvaluationProperties (hs : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hL4 : FiniteSetInBlockRingOfFine K F) (hL4p : BlockRingHenselisationAndEvaluation K F)
    (hL5 : BlockRingHenselisationOverHenselianBase K F) (hL7 : ChartRingsRegularHenselisation K F) (hL10 : ChartDerivationLatticeBasis K F) : ChartEvaluationProperties K F := by
  refine ⟨fun T hT c hc => ⟨fun j => ?_, fun j hj => TowerChart.R_inter_L hs hL1 hL5 hL7 hL10 hT hc hj⟩,
    exists_fine_blockEvaluation_xpow_mul hs hL4 hL4p⟩
  have H : c.EvaluationHypotheses := ⟨hs, hL5, hL7, hT, hc⟩
  exact ⟨H.evalLevel_isLocalEvaluation j, fun a ha => H.evalLevel_eq_blockEval j ha,
    fun h C hC hCh => H.evalLevel_xpow_linear j h hC hCh, fun h hh => H.evalLevel_mem_Rx j hh⟩

end Foliation.Curves.Local.Derivations
