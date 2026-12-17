import Foliation.Curves.Local.ThickTowers.MonomialsAndChartRings

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

open ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem basisDerivationExtension_chain_rule (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F)
    (R0 R : TowerChart F T) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart) (p'' : T.Index) :
    ∀ h ∈ T.stageField F T.numBlocks, basisDerivationExtension R (.inr (.inr p'')) h =
      ∑ p', basisDerivationExtension R (.inr (.inr p'')) (R0.normalizedCoord p') * basisDerivationExtension R0 (.inr (.inr p')) h := by
  intro h hh
  have := charZero_valuedField_of_std hStd
  let θ : Derivation k Ω Ω := basisDerivationExtension R (.inr (.inr p'')) -
    ∑ p', basisDerivationExtension R (.inr (.inr p'')) (R0.normalizedCoord p') • basisDerivationExtension R0 (.inr (.inr p'))
  have hθ : ∀ z, θ z = basisDerivationExtension R (.inr (.inr p'')) z -
      ∑ p', basisDerivationExtension R (.inr (.inr p'')) (R0.normalizedCoord p') * basisDerivationExtension R0 (.inr (.inr p')) z := by
    intro z
    have e := derivation_finsetSum_apply univ
      (fun p' => basisDerivationExtension R (.inr (.inr p'')) (R0.normalizedCoord p') • basisDerivationExtension R0 (.inr (.inr p'))) z
    simp only [θ, Derivation.coe_sub, Pi.sub_apply, e, Derivation.smul_apply, smul_eq_mul]
  have hcoord := basisDerivationExtension_coord hC.logDerivations_free hO.maxThickTower_facts hO.tower_basic_facts hT R0 hR0
  have hcoordR := basisDerivationExtension_coord hC.logDerivations_free hO.maxThickTower_facts hO.tower_basic_facts hT R hR
  have hk : θ h = 0 := by
    refine derivation_eq_zero_on_L_of_coord hStd.2 hO.tower_basic_facts hT.1 R0 hR0 le_rfl θ (fun e _ => ?_) h hh
    rw [hθ]
    rcases e with i | j | q
    · have h1 : basisDerivationExtension R (.inr (.inr p'')) (R0.coord (.inl i)) = 0 :=
        basisDerivationExtension_coord_eq_zero_of_mem_L hStd hC hO hT R hR p'' (Nat.zero_le _) (Nat.zero_le _) _
          (frame_xpow_mem_L hO.tower_basic_facts hT.1 (hR0.isBaseChart.exponent_mem i) 0)
      rw [h1, zero_sub, neg_eq_zero]
      refine sum_eq_zero fun p' _ => ?_
      rw [hcoord, if_neg (by simp), mul_zero]
    · have h1 : basisDerivationExtension R (.inr (.inr p'')) (R0.coord (.inr (.inl j))) = 0 := by
        have e : R0.coord (.inr (.inl j)) = R.coord (.inr (.inl j)) := rfl
        rw [e, hcoordR, if_neg (by simp)]
      rw [h1, zero_sub, neg_eq_zero]
      refine sum_eq_zero fun p' _ => ?_
      rw [hcoord, if_neg (by simp), mul_zero]
    · have e : R0.coord (.inr (.inr q)) = R0.normalizedCoord q := rfl
      rw [e, sum_eq_single q]
      · rw [basisDerivationExtension_coord_u hC hO hT R0 hR0, if_pos rfl, mul_one, sub_self]
      · intro p' _ hne; rw [basisDerivationExtension_coord_u hC hO hT R0 hR0, if_neg hne, mul_zero]
      · intro hq; exact absurd (mem_univ q) hq
  rw [hθ] at hk
  exact sub_eq_zero.mp hk

theorem basisDerivationExtension_mem_chart_R (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F) (R : TowerChart F T)
    (hR : R.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) {z : Ω} (hz : z ∈ R.stageRing T.numBlocks) :
    basisDerivationExtension R e z ∈ R.stageRing T.numBlocks := by
  have hzL : z ∈ T.stageField F T.numBlocks := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT.1 R hR le_rfl hz).1
  rw [(basisDerivationExtension_mem_boundedDerivations_and_extends hO.maxThickTower_facts hT R e).2 ⟨z, hzL⟩]
  exact ((hC.logDerivations_free T hT.1 R hR).2.1 e).1 ⟨z, hzL⟩ hz

theorem xpow_neg_mul_basisDerivationExtension_mem_R_of_chart_change (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F)
    (R0 R : TowerChart F T) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart) (hu0 : ∀ p, R0.normalizedCoord p ∈ R.stageRing T.numBlocks)
    (b : ℕ) (N : ℝ) {h : Ω} (hh : h ∈ T.stageField F T.numBlocks)
    (hQ2 : ∀ p' : T.Index, b ≤ p'.1.val → F.valuePow (-N) * basisDerivationExtension R0 (.inr (.inr p')) h ∈ R.stageRing T.numBlocks) :
    ∀ p'' : T.Index, b ≤ p''.1.val → F.valuePow (-N) * basisDerivationExtension R (.inr (.inr p'')) h ∈ R.stageRing T.numBlocks := by
  intro p'' hp''
  rw [basisDerivationExtension_chain_rule hStd hC hO hT R0 R hR0 hR p'' h hh, mul_sum]
  refine sum_mem fun p' _ => ?_
  by_cases hp' : p''.1.val ≤ p'.1.val
  · rw [mul_left_comm]
    exact mul_mem (basisDerivationExtension_mem_chart_R hC hO hT R hR _ (hu0 p')) (hQ2 p' (le_trans hp'' hp'))
  · have hl : p'.1.val + 1 ≤ T.numBlocks := p'.1.isLt
    have hu : R0.normalizedCoord p' ∈ T.stageField F (p'.1.val + 1) := (hO.tower_basic_facts.2.2.2.2 T hT.1 R0 hR0 p').2.1
    rw [basisDerivationExtension_coord_eq_zero_of_mem_L hStd hC hO hT R hR p'' hl (by omega) _ hu, zero_mul, mul_zero]
    exact zero_mem _

theorem evalFrom_mem_Rx_and_sub_mem_monomialMulSet (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F)
    (R0 R : TowerChart F T) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart) (hu0 : ∀ p, R0.normalizedCoord p ∈ R.stageRing T.numBlocks)
    {b : ℕ} (hb : b < T.numBlocks) {N : ℝ} (hN : N ∈ R.lattice) {h : Ω} (hh : h ∈ T.stageField F T.numBlocks)
    (hQ3 : h ∈ R.ringLocalizedMonomial T.numBlocks)
    (hQ2 : ∀ p' : T.Index, b ≤ p'.1.val → F.valuePow (-N) * basisDerivationExtension R0 (.inr (.inr p')) h ∈ R.stageRing T.numBlocks) :
    R.evalFrom b h ∈ R.ringLocalizedMonomial b ∧ h - R.evalFrom b h ∈ monomialMulSet F.valuePow (R.stageRing T.numBlocks).toSubring N := by
  have hF := hStd.2
  have h8 := xpow_neg_mul_basisDerivationExtension_mem_R_of_chart_change hStd hC hO hT R0 R hR0 hR hu0 b N hh hQ2
  obtain ⟨h1, h2⟩ := hC.taylor_expansion T hT.1 R hR b hb N hN ⟨h, hh⟩ hQ3 (fun p hp => by
    have := h8 p hp
    rwa [(basisDerivationExtension_mem_boundedDerivations_and_extends hO.maxThickTower_facts hT R (.inr (.inr p))).2 ⟨h, hh⟩] at this)
  refine ⟨h1, ?_⟩
  exact (mem_monomialMulSet_iff R.lattice F.valuePow (frame_xpow_zero hF) (frame_xpow_add_of_mem_Lat hF R hR) (R.stageRing T.numBlocks).toSubring hN _).mpr h2

end

end Foliation.Curves.Local.ThickTowers
