import Foliation.AllRanks.Local.Statement.ValuativeDerivations
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExistence
import Foliation.Curves.Local.ThickTowers.OneElementBlocks
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExists
import Foliation.Curves.Local.ThickTowers.SplittingBySmallChart
import Foliation.Curves.Local.Derivations.BoundedDerivationBasic
namespace Foliation.AllRanks.Local.SplittingOperator end Foliation.AllRanks.Local.SplittingOperator

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.SplittingOperator.strictValuationGrowth (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.DerivationOrderStrict K F := by
  intro hStd D hD hlt h hh
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_std hStd
  have hF : F.IsMonomialFrame := hStd.2
  have hCF := chartFacts_of_std K F hStd
  have hO := omegaFacts_of_std K F hStd
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have hbot : ⊥ < derivationOrder D := (mem_boundedDerivations_iff D).mp hD
  have htop : derivationOrder D ≠ ⊤ := ne_top_of_lt hlt
  have hφ : derivationOrder D = (((derivationOrder D).toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot.ne').symm
  set φ : ℝ := (derivationOrder D).toReal with hφdef
  obtain ⟨T0, hTie, htop0, -⟩ := Foliation.Curves.Local.ThickTowers.exists_isThickSingletonTowerWithOrderGap_derivationOrderOn_eq (F := F) hO.maxThickTower_facts D hD
  have hJ : 0 < T0.numBlocks := by
    rcases Nat.eq_zero_or_pos T0.numBlocks with h0 | h0
    · exfalso
      have h1 : derivationOrderOn (T0.stageField F 0) (fun z => D z) = derivationOrder D := by rw [← h0]; exact htop0
      have h2 : derivationOrderOn (frameFieldAlgClosure F) (fun z => D z) = derivationOrder D := h1
      rw [h2] at hlt
      exact lt_irrefl _ hlt
    · exact h0
  obtain ⟨τ, φ', abar, bbar, hτ, -, hc1⟩ := exists_splittingConstants_of_tieChain hF hO φ hφ T0 hTie htop0
    (fun h0 => by
      exfalso
      have h2 : derivationOrderOn (frameFieldAlgClosure F) (fun z => D z) = derivationOrder D := by rw [h0, hφ]
      rw [h2] at hlt
      exact lt_irrefl _ hlt)
  obtain ⟨hT0, hTh0, hq0, hK0, -⟩ := hTie
  obtain ⟨Tn, hTn, -, hJn, hTnTie, cn, hcn, hcnη, -⟩ :=
    exists_splitting_chart hF hO.valueGroup_facts hB hO.breadth_facts hCF.exists_chart_meeting_requirements hO.maxThickTower_facts hT0 hTh0 hq0 hK0 (ε := τ / 4)
      (div_pos hτ (by norm_num))
  have hLeq : ∀ m ≤ T0.numBlocks, T0.stageField F m = Tn.stageField F m :=
    L_eq_of_same_singletonBlocks T0 Tn T0.numBlocks le_rfl hJn (fun b _ => hq0 b) (fun b hb => (hTnTie b hb).1)
      (fun m hm => (hTnTie ⟨m, by omega⟩ hm).2)
  have hm : T0.numBlocks - 1 < Tn.numBlocks := by omega
  have hq : Tn.blockLen ⟨T0.numBlocks - 1, hm⟩ = 1 := (hTnTie ⟨T0.numBlocks - 1, hm⟩ (by simp; omega)).1
  have hw := y_eq_singletonBlockElem hm hq
  have hwT : singletonBlockElem Tn (T0.numBlocks - 1) = singletonBlockElem T0 (T0.numBlocks - 1) := (hTnTie ⟨T0.numBlocks - 1, hm⟩ (by simp; omega)).2
  have hii : T0.numBlocks - 1 + 1 = T0.numBlocks := by omega
  have hbr : breadth (Tn.stageField F (T0.numBlocks - 1)) (singletonBlockElem Tn (T0.numBlocks - 1)) = ((-φ' : ℝ) : EReal) := by
    rw [← hLeq _ (by omega), hwT]; exact (hc1 hJ).2
  have H : SplittingHypothesesAdjoin D (Tn.stageField F (T0.numBlocks - 1)) (singletonBlockElem Tn (T0.numBlocks - 1)) φ φ' τ := by
    refine ⟨hφ, ?_, ?_, hτ, hbr, ?_, derivation_mapsTo_relAlgClosureAdjoin_of_tie _ _⟩
    · rw [relAlgClosureAdjoin_singleton_eq_L_succ hm hq hw, hii, ← hLeq _ le_rfl, htop0, hφ]
    · rw [← hLeq _ (by omega)]
      by_cases htp : derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h) = ⊤
      · rw [htp]; exact le_top
      · rw [← (hc1 hJ).1 htp]
    · exact derivationOrderOn_tieDerivation_eq_of_maxThick hF hO.valueGroup_facts hB hCF.truncations_regularLocal hCF.exists_chart_meeting_requirements hCF.logDerivations_free hCF.monomial_phi_bounds hO.maxThickTower_facts hTn hm hq hw hbr
  have hηeq : cn.totalGap = ((cn.totalGap.toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (ne_top_of_lt hcnη) (eta_ne_bot cn)).symm
  let SF := AlgebraicSplitFrame.ofChartOver hF cn hTn hcn hCF.logDerivations_free hCF.monomial_phi_bounds hO.maxThickTower_facts hB cn.totalGap.toReal hηeq
    (T0.numBlocks - 1) (by omega) (Tn.stageField F (T0.numBlocks - 1)) rfl
  have hη : SF.η < τ / 4 := by
    show cn.totalGap.toReal < τ / 4
    have h := hcnη
    rw [hηeq] at h
    exact EReal.coe_lt_coe_iff.mp h
  have hL0 : frameFieldAlgClosure F ≤ Tn.stageField F (T0.numBlocks - 1) :=
    (hB.2.2.2.1 Tn hTn.1 0 (T0.numBlocks - 1) (Nat.zero_le _)).1
  have hL6 := lowComponent_and_splitDerivation_adjoin H SF hη D (le_phi_sub_self D _)
  have hL6e := splitDerivation_vanishes_residueCoordAlgClosure_xpow_and_nu_lt F H SF hη (le_phi_sub_self D _) hO.residueField_monomial_facts hO.valueGroup_facts hB hL0
  obtain ⟨-, ha, -, -, -, hc, -, hng, -, -, -, -⟩ := hL6
  obtain ⟨-, -, he3⟩ := hL6e
  have hsplit : D h = lowComponent SF D h + splitFactor SF D (singletonBlockElem Tn (T0.numBlocks - 1)) *
      splitDerivation SF D (singletonBlockElem Tn (T0.numBlocks - 1)) h := by
    have := hc h
    rw [Derivation.sub_apply] at this
    linear_combination this
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hh
  rw [hφ, add_nu_lt_nu_iff_norm_lt hh, hsplit]
  have e1 := (coe_le_phi_iff_derivationOrderGeOn.mp ha) h trivial
  have e2 := (add_nu_lt_nu_iff_norm_lt hh).mp (he3 h hh)
  have e3 := nu_eq_coe_iff_norm_eq.mp hng
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt e1 (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) hp)
  · rw [norm_mul, e3]
    calc _ < Real.exp (-(φ - φ')) * (Real.exp (-φ') * ‖h‖) :=
          mul_lt_mul_of_pos_left e2 (Real.exp_pos _)
      _ = Real.exp (-φ) * ‖h‖ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

end Foliation.AllRanks.Local.GoodLocus
