import Foliation.AllRanks.Local.DenseTowers.TowerWithAppendedBlocks
import Foliation.AllRanks.Local.DenseTowers.GradedLieOperator
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExists
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem exists_adaptedTower_of_phi_lt {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (hDD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω)
    (φ : ℝ) (hφ : derivationOrder D = (φ : EReal)) (hlt : (φ : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun h => D h)) :
    ∃ A : AdaptedTowerData F D, IsAdapted A ∧ A.φ = φ ∧ 0 < A.tieLength := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  have hF : F.IsMonomialFrame := hStd.2
  have hCF : ChartFacts K F := chartFacts_of_std K F hStd
  have hO : DifferentialFormFacts K F := omegaFacts_of_std K F hStd
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [phi_zero] at hφ
    exact EReal.coe_ne_top φ hφ.symm
  have hcase0 : derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = (φ : EReal) → φ = 0 := fun h => by
    rw [h] at hlt; exact absurd hlt (lt_irrefl _)

  obtain ⟨T0, hTie, htop, -⟩ := Foliation.Curves.Local.ThickTowers.exists_isThickSingletonTowerWithOrderGap_derivationOrderOn_eq (F := F) hO.maxThickTower_facts D hDD
  have hJpos : 0 < T0.numBlocks := by
    rcases Nat.eq_zero_or_pos T0.numBlocks with h0 | h0
    · have h1 := htop; rw [h0, hφ] at h1
      exact absurd (h1 ▸ hlt) (lt_irrefl _)
    · exact h0

  obtain ⟨τ, φ', abar, bbar, hτ, hc0, hc1⟩ := exists_splittingConstants_of_tieChain hF hO φ hφ T0 hTie htop hcase0
  obtain ⟨hT0, hTh0, hq0, hK0, hgt0⟩ := hTie

  obtain ⟨Tn, hTn, -, hJn, hTnTie, cn, hcn, hcnη, -⟩ :=
    exists_splitting_chart hF hO.valueGroup_facts hB hO.breadth_facts hCF.exists_chart_meeting_requirements hO.maxThickTower_facts hT0 hTh0 hq0 hK0 (ε := τ / 4)
      (div_pos hτ (by norm_num))

  let X : TieChainData F D :=
    { φ := φ, derivation_mem_bounded := hDD, hφ := hφ, tower := T0, tower_isTower := hT0, tower_thick := hTh0,
      tieLength := T0.numBlocks, tieLength_le := le_rfl, tie_mem_baseField := fun p _ => hK0 p, tie_blockLength_eq_one := fun b _ => hq0 b,
      derivationOrderOn_tieField_eq := by rw [htop, hφ], τ := τ, hτ := hτ, φ' := φ', xResidue := abar, tResidue := bbar,
      conditions_of_tieLength_eq_zero := hc0, conditions_of_tieLength_pos := hc1, chartTower := Tn, chartTower_maxThick := hTn, tieLength_le_chartTower := hJn,
      chartTower_tie_eq := hTnTie, natChart := cn, natChart_isChart := hcn, natChart_eta_lt := hcnη }
  have hH : SplittingHypotheses F X.toCyclicBlockSetting := X.standingFacts_toCyclicBlockSetting hStd hCF hO

  obtain ⟨C, J, hSj, hinf, -⟩ :=
    exists_complete_cyclicBlocks F X.toCyclicBlockSetting (lieDerivative_spanDifferential_estimate F X.toCyclicBlockSetting) (exists_unique_gradedLieOperator F X.toCyclicBlockSetting) hH
  have hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J := hSj.1
  have hSH : CyclicLieEstimate F (T0.stageField F T0.numBlocks) X.fixedSplitting φ' C C.μ C.ε J := hSj.2

  have hTmax := appendBlocks_maxThick hT0 hTh0 hSB hinf
  have hLlow := appendCyclicBlocks_L_of_le T0 C J F
  have hH' : ∀ (b : Fin (appendCyclicBlocks T0 C J).numBlocks), T0.numBlocks ≤ b.val → ¬ b.val < T0.numBlocks := fun b hb => by omega
  refine ⟨{ φ := φ, derivation_mem_bounded := hDD, derivation_ne_zero := hD0, hφ := hφ,
            tower := appendCyclicBlocks T0 C J, maxThick := hTmax,
            tieLength := T0.numBlocks, tieLength_le := by rw [appendCyclicBlocks_J]; omega,
            tie_blockLength_eq_one := fun b hb => by rw [appendCyclicBlocks_q_of_lt T0 C J b hb]; exact hq0 _,
            tie_mem_baseField := appendBlocks_tie_mem_baseField hK0,
            lt_derivationOrderOn_of_lt_tieLength := fun m hm => by rw [hLlow m hm.le, ← hφ]; exact hgt0 m hm,
            derivationOrderOn_tieField_eq := by rw [hLlow _ le_rfl, htop, hφ],
            τ := τ, hτ := hτ, φ' := φ', xResidue := abar, tResidue := bbar,
            conditions_of_tieLength_eq_zero := hc0,
            conditions_of_tieLength_pos := fun hi => by
              rw [hLlow _ (by omega), appendCyclicBlocks_singletonBlockElem T0 C J _ (by omega)]; exact hc1 hi,
            chartTower := Tn, chartTower_maxThick := hTn, tieLength_le_chartTower := hJn,
            chartTower_tie_eq := fun b hb => by rw [appendCyclicBlocks_singletonBlockElem T0 C J _ hb]; exact hTnTie b hb,
            natChart := cn, natChart_isChart := hcn, natChart_eta_lt := hcnη,
            β := fun b => C.β (b.val - T0.numBlocks),
            blockConst := fun p => C.coeff (p.1.val - T0.numBlocks) p.2.val,
            μ := fun b => C.μ (b.val - T0.numBlocks),
            ε := fun b => C.ε (b.val - T0.numBlocks),
            μ_pos := fun b hb => (hSB _ (appendCyclicBlocks_sub_lt b (hH' b hb))).2.2.2.2.2.2.1,
            ε_pos := fun b hb => (hSB _ (appendCyclicBlocks_sub_lt b (hH' b hb))).2.2.2.2.2.2.2,
            breadth_eq := fun p hb => by
                      obtain ⟨b, t⟩ := p
                      rw [appendBlocks_breadth_of_high hSB b (hH' b hb) t]; rfl,
            differentials_orthogonal := fun b hb => appendBlocks_formValuation_of_high hSB b (hH' b hb),
            blockConst_mem := fun p hb => by
                          obtain ⟨b, t⟩ := p
                          exact appendBlocks_blockConst_mem_of_high hSB b (hH' b hb) t }, ?_, rfl, hJpos⟩

  have hDp : (if T0.numBlocks = 0 then splitDerivationNoTie cn abar bbar D
      else splitDerivationTie cn T0.numBlocks (singletonBlockElem (appendCyclicBlocks T0 C J) (T0.numBlocks - 1)) D) = X.fixedSplitting := by
    show _ = (if T0.numBlocks = 0 then splitDerivationNoTie cn abar bbar D else splitDerivationTie cn T0.numBlocks (singletonBlockElem T0 (T0.numBlocks - 1)) D)
    by_cases h0 : T0.numBlocks = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, appendCyclicBlocks_singletonBlockElem T0 C J _ (by omega)]
  show ∀ p : (appendCyclicBlocks T0 C J).Index, T0.numBlocks ≤ p.1.val → ∀ ω : BoundedDifferentials ((appendCyclicBlocks T0 C J).stageField F T0.numBlocks),
    ω - boundedDifferential ((appendCyclicBlocks T0 C J).stageField F T0.numBlocks) ((appendCyclicBlocks T0 C J).elemAt p) ∈
      spanDifferentials ((appendCyclicBlocks T0 C J).stageField F T0.numBlocks) ((appendCyclicBlocks T0 C J).stageField F p.1) →
    (appendCyclicBlocks T0 C J).breadthAt F p - ((C.ε (p.1.val - T0.numBlocks) : ℝ) : EReal) < differentialVal ((appendCyclicBlocks T0 C J).stageField F T0.numBlocks) ω →
    (appendCyclicBlocks T0 C J).breadthAt F p + ((φ' + C.μ (p.1.val - T0.numBlocks) : ℝ) : EReal) ≤
      differentialVal ((appendCyclicBlocks T0 C J).stageField F p.1) (restrictForm ((appendCyclicBlocks T0 C J).stageField F T0.numBlocks) ((appendCyclicBlocks T0 C J).stageField F p.1)
                     (lieDerivative ((appendCyclicBlocks T0 C J).stageField F T0.numBlocks)
                       (if T0.numBlocks = 0 then splitDerivationNoTie cn abar bbar D
                         else splitDerivationTie cn T0.numBlocks (singletonBlockElem (appendCyclicBlocks T0 C J) (T0.numBlocks - 1)) D) ω) -
                     boundedDifferential ((appendCyclicBlocks T0 C J).stageField F p.1) (nextTowerElem F (appendCyclicBlocks T0 C J) (fun p => C.coeff (p.1.val - T0.numBlocks) p.2.val) φ' p))
  rw [hLlow T0.numBlocks le_rfl, hDp]
  exact appendBlocks_lieEstimate X.fixedSplitting hSB hSH

end

end

end Foliation.AllRanks.Local.DenseTowers
