import Foliation.Curves.Local.ThickTowers.TieChainCyclicTower
import Foliation.Curves.Local.ThickTowers.SplittingChartExistence
import Foliation.Curves.Local.ThickTowers.GradedLieOperator
import Foliation.Curves.Local.ThickTowers.GaloisConjugateBasisFields

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem exists_splittingConstants_of_tieChain [CharZero Ω] {F : MonomialFrame K} (hF : F.IsMonomialFrame) (hO : DifferentialFormFacts K F)
    {D : Derivation k Ω Ω} (φ : ℝ) (hφ : derivationOrder D = (φ : EReal)) (T0 : BlockTower Ω)
    (hTie : Foliation.Curves.Local.ThickTowers.IsThickSingletonTowerWithOrderGap (F := F) D T0) (htop : derivationOrderOn (T0.stageField F T0.numBlocks) (fun z => D z) = derivationOrder D)
    (hcase0 : derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = (φ : EReal) → φ = 0) :
    ∃ τ φ' : ℝ, ∃ abar : Fin F.valueRank → Ω, ∃ bbar : Fin F.residueTrdeg → Ω, 0 < τ ∧
      (T0.numBlocks = 0 → φ = 0 ∧ φ' = 0 ∧
        (∀ l, abar l ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.valueCoord l) / F.valueCoord l - abar l)) ∧
        (∀ j, bbar j ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.residueCoord j) - bbar j))) ∧
      (0 < T0.numBlocks → (derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h) ≠ ⊤ →
          ((φ + τ : ℝ) : EReal) = derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h)) ∧
        breadth (T0.stageField F (T0.numBlocks - 1)) (singletonBlockElem T0 (T0.numBlocks - 1)) = ((-φ' : ℝ) : EReal)) := by
  by_cases h0 : T0.numBlocks = 0
  · have hL0 : derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = (φ : EReal) := by
      have := htop; rw [h0, hφ] at this; exact this
    have hφ0 := hcase0 hL0
    obtain ⟨abar, bbar, τ, hτ, hab, hbb⟩ :=
      Foliation.Curves.Local.ThickTowers.exists_residues_of_nonneg_derivationOrderOn hO.residueField_monomial_facts hF D (by rw [hL0, hφ0]; simp)
    exact ⟨τ, 0, abar, bbar, hτ, fun _ => ⟨hφ0, rfl, hab, hbb⟩, fun h => absurd h (by omega)⟩
  · have hm : T0.numBlocks - 1 < T0.numBlocks := by omega
    have hgt : derivationOrder D < derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun z => D z) := hTie.2.2.2.2 _ hm
    have hq : T0.blockLen ⟨T0.numBlocks - 1, hm⟩ = 1 := hTie.2.2.1 _
    have hbrtop : breadth (T0.stageField F (T0.numBlocks - 1)) (singletonBlockElem T0 (T0.numBlocks - 1)) ≠ ⊤ := by
      have := hTie.2.1 ⟨⟨T0.numBlocks - 1, hm⟩, ⟨0, by omega⟩⟩
      simp only [BlockTower.breadthAt, BlockTower.elemAt] at this
      rwa [y_eq_singletonBlockElem hm hq] at this
    have hbr : breadth (T0.stageField F (T0.numBlocks - 1)) (singletonBlockElem T0 (T0.numBlocks - 1)) =
        ((-(-(breadth (T0.stageField F (T0.numBlocks - 1)) (singletonBlockElem T0 (T0.numBlocks - 1))).toReal) : ℝ) : EReal) := by
      rw [neg_neg, EReal.coe_toReal hbrtop (br_ne_bot _ _)]
    by_cases htp : derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h) = ⊤
    · exact ⟨1, _, 0, 0, one_pos, fun h => absurd h h0, fun _ => ⟨fun h => absurd htp h, hbr⟩⟩
    · have hnb : derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h) ≠ ⊥ := ne_bot_of_gt hgt
      have hcoe := EReal.coe_toReal htp hnb
      refine ⟨(derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h)).toReal - φ, _, 0, 0, ?_,
        fun h => absurd h h0, fun _ => ⟨fun _ => ?_, hbr⟩⟩
      · rw [hφ, ← hcoe] at hgt
        have := EReal.coe_lt_coe_iff.mp hgt
        linarith
      · rw [show φ + ((derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h)).toReal - φ) =
          (derivationOrderOn (T0.stageField F (T0.numBlocks - 1)) (fun h => D h)).toReal by ring, hcoe]

variable {F : MonomialFrame K}

theorem exists_adaptedTowerData_isAdapted_phi_eq_of_splittingMapsIntoKhat (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (hG0 : ResidueSplittingMapsIntoKhat K F) (hG1 : TieElementSplittingMapsIntoKhat K F)
    (D : Derivation k Ω Ω) (hDD : D ∈ Derivations.boundedDerivations k Ω) (hD0 : D ≠ 0) (hDK : ∀ h ∈ completionIn K, D h ∈ completionIn K)
    (φ : ℝ) (hφ : derivationOrder D = (φ : EReal))
    (hcase0 : derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = (φ : EReal) → φ = 0) :
    ∃ A : AdaptedTowerData F D, IsAdaptedTower A ∧ A.φ = φ := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  have hF : F.IsMonomialFrame := hStd.2
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts

  obtain ⟨T0, hTie, htop, -⟩ := Foliation.Curves.Local.ThickTowers.exists_isThickSingletonTowerWithOrderGap_derivationOrderOn_eq (F := F) hO.maxThickTower_facts D hDD
  obtain ⟨τ, φ', abar, bbar, hτ, hc0, hc1⟩ := exists_splittingConstants_of_tieChain hF hO φ hφ T0 hTie htop hcase0
  obtain ⟨hT0, hTh0, hq0, hK0, hgt0⟩ := hTie

  obtain ⟨Tn, hTn, hTnK, hJn, hTnTie, cn, hcn, hcnη, hcnKh⟩ :=
    exists_splitting_chart hF hO.valueGroup_facts hB hO.breadth_facts hCF.exists_chart_meeting_requirements hO.maxThickTower_facts hT0 hTh0 hq0 hK0 (ε := τ / 4)
      (div_pos hτ (by norm_num))

  let X : TieChainSplittingData F D :=
    { φ := φ, mem_boundedDerivations := hDD, mapsTo_completionIn := hDK, hφ := hφ, tower := T0, tower_isTower := hT0, tower_thick := hTh0,
      tower_generator_mem_K := hK0, tieLength := T0.numBlocks, tieLength_le := le_rfl, tie_blockSize_eq_one := fun b _ => hq0 b,
      derivationOrderOn_tieTop_eq_phi := by rw [htop, hφ], τ := τ, hτ := hτ, φ' := φ', residuesX := abar, residuesT := bbar,
      of_tieLength_eq_zero := hc0, of_tieLength_pos := hc1, maxTower := Tn, maxTower_isMaxThick := hTn, maxTower_generator_mem_K := hTnK, tieLength_le_maxTower := hJn,
      maxTower_tie_eq := hTnTie, splittingChart := cn, splittingChart_isChart := hcn, splittingChart_eta_lt := hcnη, splittingChart_centre_mem_Kh := hcnKh }
  have hH : X.toCyclicBlockSetting.IsStandard F := X.toCyclicBlockSetting_isStandard_of_splittingMapsIntoKhat hStd hCF hO hG0 hG1

  obtain ⟨C, J, hSj, hinf, -⟩ :=
    exists_maximal_cyclicData F X.toCyclicBlockSetting (add_le_differentialVal_restrictForm_lieDerivative F X.toCyclicBlockSetting) (existsUnique_gradedLieOperator F X.toCyclicBlockSetting) hH
  have hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J := hSj.1
  have hSH : CyclicLieEstimate F (T0.stageField F T0.numBlocks) X.splitDerivation φ' C C.μ C.ε J := hSj.2

  have hTmax := appendCyclicBlocks_isMaxThick hT0 hTh0 hSB hinf
  have hTK := appendCyclicBlocks_mem_K hK0 hSB
  have hLlow := appendCyclicBlocks_L_of_le T0 C J F
  have hH' : ∀ (b : Fin (appendCyclicBlocks T0 C J).numBlocks), T0.numBlocks ≤ b.val → ¬ b.val < T0.numBlocks := fun b hb => by omega
  refine ⟨{ φ := φ, mem_boundedDerivations := hDD, ne_zero := hD0, mapsTo_khat := hDK, hφ := hφ,
            tower := appendCyclicBlocks T0 C J, isMaxThick := hTmax, elem_mem := hTK,
            tieLength := T0.numBlocks, tieLength_le := by rw [appendCyclicBlocks_J]; omega,
            tieBlock_card_eq_one := fun b hb => by rw [appendCyclicBlocks_q_of_lt T0 C J b hb]; exact hq0 _,
            phi_lt_derivationOrderOn_below_tie := fun m hm => by rw [hLlow m hm.le, ← hφ]; exact hgt0 m hm,
            derivationOrderOn_tieField_eq := by rw [hLlow _ le_rfl, htop, hφ],
            τ := τ, hτ := hτ, φ' := φ', residueX := abar, residueT := bbar,
            noTie_spec := hc0,
            tie_spec := fun hi => by
              rw [hLlow _ (by omega), appendCyclicBlocks_singletonBlockElem T0 C J _ (by omega)]; exact hc1 hi,
            splitTower := Tn, splitTower_isMaxThick := hTn, splitTower_elem_mem := hTnK, tieLength_le_splitTower := hJn,
            splitTower_tie := fun b hb => by rw [appendCyclicBlocks_singletonBlockElem T0 C J _ hb]; exact hTnTie b hb,
            splitChart := cn, splitChart_isChart := hcn, splitChart_eta_lt := hcnη, splitChart_centre_mem_kh := hcnKh,
            β := fun b => C.β (b.val - T0.numBlocks),
            blockConst := fun p => C.coeff (p.1.val - T0.numBlocks) p.2.val,
            μ := fun b => C.μ (b.val - T0.numBlocks),
            ε := fun b => C.ε (b.val - T0.numBlocks),
            μ_pos := fun b hb => (hSB _ (appendCyclicBlocks_sub_lt b (hH' b hb))).2.2.2.2.2.2.1,
            ε_pos := fun b hb => (hSB _ (appendCyclicBlocks_sub_lt b (hH' b hb))).2.2.2.2.2.2.2,
            breadth_eq := fun p hb => by
                      obtain ⟨b, t⟩ := p
                      rw [appendCyclicBlocks_b_of_not_lt hSB b (hH' b hb) t]; rfl,
            differentials_orthogonal := fun b hb => appendCyclicBlocks_boundedDifferential_orthogonal_of_not_lt hSB b (hH' b hb),
            blockConst_spec := fun p hb => by
                           obtain ⟨b, t⟩ := p
                           exact appendCyclicBlocks_coeff_mem_residueCoordAlgClosure_of_not_lt hSB b (hH' b hb) t }, ?_, rfl⟩

  have hDp : (if T0.numBlocks = 0 then splitDerivationNoTie cn abar bbar D
      else splitDerivationTie cn T0.numBlocks (singletonBlockElem (appendCyclicBlocks T0 C J) (T0.numBlocks - 1)) D) = X.splitDerivation := by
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
  exact appendCyclicBlocks_lieDerivativeEstimate_of_cyclicLieEstimate X.splitDerivation hSB hSH

theorem exists_adaptedTowerData_isAdapted_phi_eq (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (D : Derivation k Ω Ω) (hDD : D ∈ Derivations.boundedDerivations k Ω) (hD0 : D ≠ 0) (hDK : ∀ h ∈ completionIn K, D h ∈ completionIn K)
    (φ : ℝ) (hφ : derivationOrder D = (φ : EReal))
    (hcase0 : derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = (φ : EReal) → φ = 0) :
    ∃ A : AdaptedTowerData F D, IsAdaptedTower A ∧ A.φ = φ := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  exact exists_adaptedTowerData_isAdapted_phi_eq_of_splittingMapsIntoKhat hStd hCF hO
    (residueSplittingMapsIntoKhat hStd.2 hO.residueField_monomial_facts hO.henselization_completion_facts hO.tower_basic_facts hCF.logDerivations_free hO.maxThickTower_facts)
    (tieElementSplittingMapsIntoKhat hStd.2 hO.residueField_monomial_facts hO.henselization_completion_facts hO.tower_basic_facts hCF.logDerivations_free hO.maxThickTower_facts) D hDD hD0 hDK φ hφ hcase0

theorem exists_adaptedTowerData_isAdapted (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (D : Derivation k Ω Ω) (hDD : D ∈ Derivations.boundedDerivations k Ω) (hD0 : D ≠ 0) (hDK : ∀ h ∈ completionIn K, D h ∈ completionIn K)
    (φ : ℝ) (hφ : derivationOrder D = (φ : EReal))
    (hcase0 : derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = (φ : EReal) → φ = 0) :
    ∃ A : AdaptedTowerData F D, IsAdaptedTower A :=
  let ⟨A, hA, _⟩ := exists_adaptedTowerData_isAdapted_phi_eq hStd hCF hO D hDD hD0 hDK φ hφ hcase0
  ⟨A, hA⟩

end

theorem AdaptedTowerData.toCyclicBlockSetting_isStandard {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F)
    (hO : DifferentialFormFacts K F) (D : Derivation k Ω Ω) (A : AdaptedTowerData F D) : A.toCyclicBlockSetting.IsStandard F := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  exact A.toCyclicBlockSetting_isStandard_of_splittingMapsIntoKhat hStd hCF hO
    (residueSplittingMapsIntoKhat hStd.2 hO.residueField_monomial_facts hO.henselization_completion_facts hO.tower_basic_facts hCF.logDerivations_free hO.maxThickTower_facts)
    (tieElementSplittingMapsIntoKhat hStd.2 hO.residueField_monomial_facts hO.henselization_completion_facts hO.tower_basic_facts hCF.logDerivations_free hO.maxThickTower_facts) D

end

end Foliation.Curves.Local.ThickTowers
