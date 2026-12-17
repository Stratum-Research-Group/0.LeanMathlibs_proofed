import Foliation.Curves.Local.ThickTowers.SplittingBySmallChart
import Foliation.Curves.Local.ThickTowers.OneElementBlocks
import Foliation.Curves.Local.ThickTowers.LieDerivativeGain

open Foliation.Curves.Local.Derivations

universe u
namespace Foliation.Curves.Local.ThickTowers
noncomputable section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k Ω Ω}

theorem eta_eq_coe_toReal_of_thick {T : BlockTower Ω} (hTh : T.IsThick F) (c : TowerChart F T) :
    c.totalGap = (((c.totalGap).toReal : ℝ) : EReal) := by
  have : ∀ p : T.Index, T.breadthAt F p - ((c.radius p : ℝ) : EReal) =
      (((T.breadthAt F p).toReal - c.radius p : ℝ) : EReal) := fun p => by
    rw [EReal.coe_sub, EReal.coe_toReal (hTh p) (br_ne_bot_at_zero _ _)]
  have h : c.totalGap = ((∑ p, ((T.breadthAt F p).toReal - c.radius p) : ℝ) : EReal) := by
    rw [TowerChart.totalGap, ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun p _ => this p
  rw [h, EReal.toReal_coe]

variable {T : BlockTower Ω}

theorem sum_levelCoordIndices {X : Type*} [AddCommMonoid X] (m : ℕ) (f : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → X) :
    ∑ e ∈ levelCoordIndices F T m, f e = ∑ l, f (.inl l) + (∑ j, f (.inr (.inl j)) +
      ∑ p ∈ Finset.univ.filter (fun p : T.Index => p.1.val < m), f (.inr (.inr p))) := by
  classical
  have hs : levelCoordIndices F T m = Finset.univ.filter (fun e => BasisIndexAtLevel F T m e) := by
    ext e; simp [mem_levelCoordIndices]
  rw [hs, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_filter]
  simp [BasisIndexAtLevel]
  congr 2
  exact Finset.sum_congr rfl fun p _ => by split_ifs with h <;> simp [h]

theorem lowPartTie_eq_lowComponent_ofChart (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F) (hc : c.IsTowerChart)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (i : ℕ) (hi : i - 1 ≤ T.numBlocks) (E : Derivation k Ω Ω) :
    lowPartTie c i E = lowComponent (AlgebraicSplitFrame.ofChart hF c hT hc hL10 hL14 hL15 hB η hη (i - 1) hi) E := by
  classical
  rw [lowComponent, frameCombination, AlgebraicSplitFrame.ofChart_θ]
  show lowPartTie c i E = (∑ e ∈ levelCoordIndices F T (i - 1), (E (c.coord e) / chartNormalizer c e) • basisDerivationExtension c e : Derivation k Ω Ω)
  rw [sum_levelCoordIndices (X := Derivation k Ω Ω) (i - 1), lowPartTie, add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp [chartNormalizer, TowerChart.coord]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [chartNormalizer, TowerChart.coord]
  · have : Finset.univ.filter (fun p : T.Index => p.1.val + 1 < i) =
          Finset.univ.filter (fun p : T.Index => p.1.val < i - 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [chartNormalizer, TowerChart.coord]

theorem splitDerivationTie_eq_splitDerivation_ofChart (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F) (hc : c.IsTowerChart)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (i : ℕ) (hi : i - 1 ≤ T.numBlocks) (w : Ω) (E : Derivation k Ω Ω) :
    splitDerivationTie c i w E = splitDerivation (AlgebraicSplitFrame.ofChart hF c hT hc hL10 hL14 hL15 hB η hη (i - 1) hi) E w ∧
    splitFactorTie c i w E = splitFactor (AlgebraicSplitFrame.ofChart hF c hT hc hL10 hL14 hL15 hB η hη (i - 1) hi) E w := by
  have h := lowPartTie_eq_lowComponent_ofChart hF c hT hc hL10 hL14 hL15 hB η hη i hi E
  refine ⟨?_, ?_⟩
  · rw [splitDerivationTie, splitDerivation, splitFactorTie, splitFactor, h]
  · rw [splitFactorTie, splitFactor, h]

theorem lowPartTie_eq_lowComponent_ofChartOver (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F) (hc : c.IsTowerChart)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (i : ℕ) (hi : i - 1 ≤ T.numBlocks) (B : IntermediateField k Ω)
    (hBm : T.stageField F (i - 1) = B) (E : Derivation k Ω Ω) :
    lowPartTie c i E = lowComponent (AlgebraicSplitFrame.ofChartOver hF c hT hc hL10 hL14 hL15 hB η hη (i - 1) hi B hBm) E := by
  rw [lowPartTie_eq_lowComponent_ofChart hF c hT hc hL10 hL14 hL15 hB η hη i hi E]
  rfl

theorem splitDerivationTie_eq_splitDerivation_ofChartOver (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F) (hc : c.IsTowerChart)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (i : ℕ) (hi : i - 1 ≤ T.numBlocks) (B : IntermediateField k Ω)
    (hBm : T.stageField F (i - 1) = B) (w : Ω) (E : Derivation k Ω Ω) :
    splitDerivationTie c i w E = splitDerivation (AlgebraicSplitFrame.ofChartOver hF c hT hc hL10 hL14 hL15 hB η hη (i - 1) hi B hBm) E w ∧
    splitFactorTie c i w E = splitFactor (AlgebraicSplitFrame.ofChartOver hF c hT hc hL10 hL14 hL15 hB η hη (i - 1) hi B hBm) E w := by
  have h := lowPartTie_eq_lowComponent_ofChartOver hF c hT hc hL10 hL14 hL15 hB η hη i hi B hBm E
  exact ⟨by rw [splitDerivationTie, splitDerivation, splitFactorTie, splitFactor, h], by rw [splitFactorTie, splitFactor, h]⟩

section Nat
variable [CharZero Ω]

theorem natLogDerivX_eq_natLogDerivXComb (hF : F.IsMonomialFrame) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (l : Fin F.valueRank) :
    natLogDerivX c l = natLogDerivXComb hF c l := by
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ (∀ l', θ (F.valueCoord l') = if l = l' then F.valueCoord l else 0) ∧
      (∀ j, θ (F.residueCoord j) = 0) ∧ ∀ p, θ (c.normalizedCoord p) = 0 :=
    ⟨natLogDerivXComb hF c l, natLogDerivXComb_mem_boundedDerivations hF hL10 hL15 hB hT c hc l, natLogDerivXComb_x hF hL10 hL15 hB hT c hc l,
      natLogDerivXComb_t hF hL10 hL15 hB hT c hc l, natLogDerivXComb_u hF hL10 hL15 hB hT c hc l⟩
  unfold natLogDerivX
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec
  refine ext_boundedDerivations_of_eq_on_coords hF hL10 hL15 hB hT c hc _ _ h1 (natLogDerivXComb_mem_boundedDerivations hF hL10 hL15 hB hT c hc l)
    (fun l' => by rw [h2, natLogDerivXComb_x hF hL10 hL15 hB hT c hc]) (fun j => by rw [h3, natLogDerivXComb_t hF hL10 hL15 hB hT c hc])
    (fun p => by rw [h4, natLogDerivXComb_u hF hL10 hL15 hB hT c hc])

theorem splitDerivationNoTie_eq_splitDerivationBase_ofChart [CharZero k] (hF : F.IsMonomialFrame) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (hset : IsCompletedAlgClosureSetup K)
    (hL14 : ChartDerivationsMonomialAndBounded K F) (η : ℝ) (hη : c.totalGap = (η : EReal)) (abar : Fin F.valueRank → Ω) (bbar : Fin F.residueTrdeg → Ω)
    (E : Derivation k Ω Ω) :
    splitDerivationNoTie c abar bbar E =
      splitDerivationBase (BaseDualFrame.ofChart hF hL10 hL15 hB hT c hc hset hL14 η hη) (Sum.elim abar bbar) E := by
  rw [splitDerivationNoTie, splitDerivationBase, lowPartNoTie, lowComponentBase, frameCombination, Fintype.sum_sum_type]
  congr 2
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [natLogDerivX_eq_natLogDerivXComb hF hL10 hL15 hB hT c hc l]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    show _ = (E (F.residueCoord j) / 1 - bbar j) • basisDerivationExtension c (.inr (.inl j))
    rw [div_one]

end Nat

def AdaptedTowerData.splitByChart (A : AdaptedTowerData F D) {Tn : BlockTower Ω} (cn : TowerChart F Tn)
    (E : Derivation k Ω Ω) : Derivation k Ω Ω := by
  classical exact
  if A.tieLength = 0 then splitDerivationNoTie cn A.residueX A.residueT E else splitDerivationTie cn A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) E

theorem AdaptedTowerData.dp_eq_splitByChart (A : AdaptedTowerData F D) : A.splitDerivation = A.splitByChart A.splitChart D := rfl

theorem singletonBlockElem_mem_topField (A : AdaptedTowerData F D) (hi : 0 < A.tieLength) : singletonBlockElem A.tower (A.tieLength - 1) ∈ A.topField := by
  have hm : A.tieLength - 1 < A.tower.numBlocks := by have := A.tieLength_le; omega
  have hq : A.tower.blockLen ⟨A.tieLength - 1, hm⟩ = 1 := A.tieBlock_card_eq_one _ (by simp; omega)
  have h0 : 0 < A.tower.blockLen ⟨A.tieLength - 1, hm⟩ := by omega
  have : singletonBlockElem A.tower (A.tieLength - 1) = A.tower.generator ⟨A.tieLength - 1, hm⟩ ⟨0, h0⟩ := by
    unfold singletonBlockElem; rw [dif_pos hm, dif_pos h0]
  rw [this]
  exact A.tower.L_mono F (show (⟨A.tieLength - 1, hm⟩ : Fin A.tower.numBlocks).val + 1 ≤ A.tower.numBlocks from Nat.succ_le_of_lt hm)
    (A.tower.y_mem_L_succ F ⟨A.tieLength - 1, hm⟩ ⟨0, h0⟩)

theorem chart_frame_mem_top_field (hB : TowerFieldsBasicFacts K F) (hL15 : MaxThickTowerDerivationStructure K F) {T : BlockTower Ω} (hT : T.IsMaximalThick F)
    (c : TowerChart F T) (hc : c.IsTowerChart) :
    (∀ e, ∀ a ∈ T.stageField F T.numBlocks, basisDerivationExtension c e a ∈ T.stageField F T.numBlocks) ∧ (∀ e, c.coord e ∈ T.stageField F T.numBlocks) ∧
      (∀ e, chartNormalizer c e ∈ T.stageField F T.numBlocks) := by
  refine ⟨fun e a ha => ?_, fun e => chart_coord_mem_L c hT.1 hc hB e, fun e => ?_⟩
  · rw [(basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c e).2 ⟨a, ha⟩]; exact (c.basisDerivation e ⟨a, ha⟩).2
  · unfold chartNormalizer; split_ifs
    · exact chart_coord_mem_L c hT.1 hc hB e
    · exact one_mem _

theorem exists_small_chart_splitting_of_pos (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (A : AdaptedTowerData F D) (hAd : IsAdaptedTower A) (hS : A.toCyclicBlockSetting.IsStandard F)
    (hi : 0 < A.tieLength) (Dsh : Derivation k A.topField A.topField)
    (hDsh : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω))) :
    ∃ R0 : TowerChart F A.tower, R0.IsTowerChart ∧ ∃ η₀ : ℝ, R0.totalGap = (η₀ : EReal) ∧ 0 ≤ η₀ ∧
      η₀ < min (adaptedMinEps A) (adaptedMinMu A / 10) ∧ η₀ < A.τ / 4 ∧
      (∀ p : A.tower.Index, A.tower.breadthAt F p - (η₀ : EReal) ≤ ((R0.radius p : ℝ) : EReal) ∧
        ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p)) ∧

      (∀ a ∈ A.topField, A.splitByChart R0 (extendTopDerivation A Dsh) a ∈ A.topField) ∧
      splitFactorTie R0 A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) (extendTopDerivation A Dsh) ∈ A.topField ∧

      (∀ a ∈ A.tower.stageField F (A.tieLength - 1), A.splitByChart R0 (extendTopDerivation A Dsh) a = 0) ∧
      A.splitByChart R0 (extendTopDerivation A Dsh) (singletonBlockElem A.tower (A.tieLength - 1)) = 1 ∧
      (∀ a ∈ A.tieField, A.splitByChart R0 (extendTopDerivation A Dsh) a ∈ A.tieField) ∧
      derivationOrder (A.splitByChart R0 (extendTopDerivation A Dsh)) = (A.φ' : EReal) ∧
      splitFactorTie R0 A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) (extendTopDerivation A Dsh) ≠ 0 ∧
      addVal (splitFactorTie R0 A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) (extendTopDerivation A Dsh)) = ((A.φ - A.φ' : ℝ) : EReal) ∧

      A.splitByChart R0 (extendTopDerivation A Dsh) - A.splitDerivation ∈ boundedDerivationsKilling A.tieField ∧
      ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (A.splitByChart R0 (extendTopDerivation A Dsh) - A.splitDerivation) ∧
      A.TowerIndexedLieEstimate (A.splitByChart R0 (extendTopDerivation A Dsh)) (fun _ => adaptedMinMu A) (fun _ => adaptedMinEps A) ∧

      ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∃ hr : derivNextDefect A R0 (A.splitByChart R0 (extendTopDerivation A Dsh)) p ∈ A.topField,
        A.tower.breadthAt F p + ((A.φ' + adaptedMinMu A : ℝ) : EReal) ≤
          differentialVal (A.tower.stageField F p.1) (boundedDifferential (A.tower.stageField F p.1) (derivNextDefect A R0 (A.splitByChart R0 (extendTopDerivation A Dsh)) p)) ∧
        ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
          A.tower.breadthAt F p + ((A.φ' + adaptedMinMu A - η₀ : ℝ) : EReal) ≤
            addVal ((R0.basisDerivation (.inr (.inr p')) ⟨derivNextDefect A R0 (A.splitByChart R0 (extendTopDerivation A Dsh)) p, hr⟩ : A.topField) : Ω) := by
  haveI := charZero_of_std hStd
  have hF : F.IsMonomialFrame := hStd.2
  have hB := towerFieldsBasicFacts K F hStd
  have hL10 := hCF.logDerivations_free
  have hL14 := hCF.monomial_phi_bounds
  have hL15 := hO.maxThickTower_facts
  have hi0 : A.tieLength ≠ 0 := by omega
  have hm : A.tieLength - 1 ≤ A.tower.numBlocks := by have := A.tieLength_le; omega
  set w := singletonBlockElem A.tower (A.tieLength - 1) with hw

  obtain ⟨R0, hR0, η₀, hη, h0, hlt, hτ4, hε, hgap⟩ := exists_chart_eta_lt_adaptedMin hStd hCF.exists_chart_meeting_requirements A

  obtain ⟨hEDD, -, hEtop, -, hE⟩ := extendTopDerivation_mem_and_phi_le hL15 A Dsh hDsh
  set E := extendTopDerivation A Dsh with hEdef
  have H := A.splittingHypothesesAdjoin hi hF hO.valueGroup_facts hB hCF.truncations_regularLocal hCF.exists_chart_meeting_requirements hL10 hL14 hL15
  set Fn := A.splitFrame hF hL10 hL14 hL15 hB with hFn
  have hDp : A.splitDerivation = splitDerivation Fn D w := by
    rw [A.dp_eq_splitByChart, AdaptedTowerData.splitByChart, if_neg hi0]
    exact (splitDerivationTie_eq_splitDerivation_ofChartOver hF A.splitChart A.splitTower_isMaxThick A.splitChart_isChart hL10 hL14 hL15 hB A.natChartEta A.natChartEta_eq A.tieLength
      (by have := A.tieLength_le_splitTower; omega) (A.tower.stageField F (A.tieLength - 1)) (A.L_eq_splitTower_L (A.tieLength - 1) (by omega)).symm w D).1
  set F0 := AlgebraicSplitFrame.ofChartOver hF R0 A.isMaxThick hR0 hL10 hL14 hL15 hB η₀ hη (A.tieLength - 1) hm
    (A.tower.stageField F (A.tieLength - 1)) rfl with hF0
  have hF0η : F0.η < A.τ / 4 := hτ4
  obtain ⟨hsp, hgp⟩ := splitDerivationTie_eq_splitDerivation_ofChartOver hF R0 A.isMaxThick hR0 hL10 hL14 hL15 hB η₀ hη A.tieLength hm
    (A.tower.stageField F (A.tieLength - 1)) rfl w E
  have hnew : A.splitByChart R0 E = splitDerivation F0 E w := by
    rw [AdaptedTowerData.splitByChart, if_neg hi0, hsp]
  obtain ⟨hβ, hφβ, hH, hDD', hLL'⟩ :=
    algebraicSplitFrame_splitting_stable hStd A hi H Fn (A.splitFrame_η hF hL10 hL14 hL15 hB) hDp F0 hF0η E hE hAd hS (sH_add_of_le_phi F A.toCyclicBlockSetting)
  obtain ⟨-, -, -, -, hk, -, hg0, hng, hkL, hw1, -, hphi⟩ :=
    algebraicSplitFrame_splitting_bounds hStd A H F0 hF0η E hE
  obtain ⟨hθt, hξt, hnt⟩ := chart_frame_mem_top_field hB hL15 A.isMaxThick R0 hR0
  obtain ⟨-, hgt, hDt⟩ := algebraicSplitFrame_splitting_mapsTo F0 A.topField (fun p _ a ha => hθt p a ha) (fun p _ => hξt p)
    (fun p _ => hnt p) E hEtop (singletonBlockElem_mem_topField A hi)
  rw [← hnew] at hβ hφβ hH hDD' hLL' hkL hw1 hphi hDt
  rw [← hgp] at hgt hg0 hng
  refine ⟨R0, hR0, η₀, hη, h0, hlt, hτ4, hgap, hDt, hgt, hkL, hw1, hLL', hphi, hg0, hng, hβ, hφβ, hH, ?_⟩
  exact derivNextDefect_mem_and_le_nu_partial hStd hO A R0 hR0 hη hε (fun p => (hgap p).1) _ hDD' hLL' hDt hH

theorem exists_small_chart_splitting_of_eq_zero (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (A : AdaptedTowerData F D) (hAd : IsAdaptedTower A) (hS : A.toCyclicBlockSetting.IsStandard F)
    (hi : A.tieLength = 0) (Dsh : Derivation k A.topField A.topField)
    (hDsh : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω))) :
    ∃ R0 : TowerChart F A.tower, R0.IsTowerChart ∧ ∃ η₀ : ℝ, R0.totalGap = (η₀ : EReal) ∧ 0 ≤ η₀ ∧
      η₀ < min (adaptedMinEps A) (adaptedMinMu A / 10) ∧ η₀ < A.τ / 4 ∧
      (∀ p : A.tower.Index, A.tower.breadthAt F p - (η₀ : EReal) ≤ ((R0.radius p : ℝ) : EReal) ∧
        ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p)) ∧

      (∀ a ∈ A.topField, A.splitByChart R0 (extendTopDerivation A Dsh) a ∈ A.topField) ∧

      (∀ l, A.splitByChart R0 (extendTopDerivation A Dsh) (F.valueCoord l) = A.residueX l * F.valueCoord l) ∧
      (∀ j, A.splitByChart R0 (extendTopDerivation A Dsh) (F.residueCoord j) = A.residueT j) ∧
      (∀ a ∈ A.tieField, A.splitByChart R0 (extendTopDerivation A Dsh) a ∈ A.tieField) ∧
      derivationOrder (A.splitByChart R0 (extendTopDerivation A Dsh)) = (A.φ' : EReal) ∧

      A.splitByChart R0 (extendTopDerivation A Dsh) - A.splitDerivation ∈ boundedDerivationsKilling A.tieField ∧
      ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (A.splitByChart R0 (extendTopDerivation A Dsh) - A.splitDerivation) ∧
      A.TowerIndexedLieEstimate (A.splitByChart R0 (extendTopDerivation A Dsh)) (fun _ => adaptedMinMu A) (fun _ => adaptedMinEps A) ∧

      ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∃ hr : derivNextDefect A R0 (A.splitByChart R0 (extendTopDerivation A Dsh)) p ∈ A.topField,
        A.tower.breadthAt F p + ((A.φ' + adaptedMinMu A : ℝ) : EReal) ≤
          differentialVal (A.tower.stageField F p.1) (boundedDifferential (A.tower.stageField F p.1) (derivNextDefect A R0 (A.splitByChart R0 (extendTopDerivation A Dsh)) p)) ∧
        ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
          A.tower.breadthAt F p + ((A.φ' + adaptedMinMu A - η₀ : ℝ) : EReal) ≤
            addVal ((R0.basisDerivation (.inr (.inr p')) ⟨derivNextDefect A R0 (A.splitByChart R0 (extendTopDerivation A Dsh)) p, hr⟩ : A.topField) : Ω) := by
  haveI := charZero_of_std hStd
  haveI : CharZero k := hStd.1.1
  have hset : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hF : F.IsMonomialFrame := hStd.2
  have hB := towerFieldsBasicFacts K F hStd
  have hL10 := hCF.logDerivations_free
  have hL14 := hCF.monomial_phi_bounds
  have hL15 := hO.maxThickTower_facts
  obtain ⟨hφ0, hφ'0, hab, hbb⟩ := A.noTie_spec hi

  obtain ⟨R0, hR0, η₀, hη, h0, hlt, hτ4, hε, hgap⟩ := exists_chart_eta_lt_adaptedMin hStd hCF.exists_chart_meeting_requirements A

  obtain ⟨hEDD, -, hEtop, -, hE⟩ := extendTopDerivation_mem_and_phi_le hL15 A Dsh hDsh
  set E := extendTopDerivation A Dsh with hEdef
  have H := A.splittingHypothesesBase hi hF
  set Fn := A.natFrame hset hF hL10 hL14 hL15 hB with hFn
  have hDp : A.splitDerivation = splitDerivationBase Fn (Sum.elim A.residueX A.residueT) D := by
    rw [A.dp_eq_splitByChart, AdaptedTowerData.splitByChart, if_pos hi]
    exact splitDerivationNoTie_eq_splitDerivationBase_ofChart hF hL10 hL15 hB A.splitTower_isMaxThick A.splitChart A.splitChart_isChart hset hL14 A.natChartEta A.natChartEta_eq A.residueX A.residueT D
  set F0 := BaseDualFrame.ofChart hF hL10 hL15 hB A.isMaxThick R0 hR0 hset hL14 η₀ hη with hF0
  have hF0η : F0.η < A.τ / 4 := hτ4
  have hnew : A.splitByChart R0 E = splitDerivationBase F0 (Sum.elim A.residueX A.residueT) E := by
    rw [AdaptedTowerData.splitByChart, if_pos hi]
    exact splitDerivationNoTie_eq_splitDerivationBase_ofChart hF hL10 hL15 hB A.isMaxThick R0 hR0 hset hL14 η₀ hη A.residueX A.residueT E
  obtain ⟨hβ, hφβ, hH, hDD', hLL'⟩ :=
    baseDualFrame_splitting_stable hStd A hi H Fn (A.natFrame_η hset hF hL10 hL14 hL15 hB) hDp F0 hF0η E hE hAd hS (sH_add_of_le_phi F A.toCyclicBlockSetting)
  obtain ⟨-, -, hphi, -, hxt, -, -⟩ := baseDualFrame_splitting_bounds hStd A H F0 hF0η E hE
  obtain ⟨hθt, -, -⟩ := chart_frame_mem_top_field hB hL15 A.isMaxThick R0 hR0
  have hL0top : frameFieldAlgClosure F ≤ A.topField := A.tower.L_mono F (Nat.zero_le _)
  have hDt := (baseDualFrame_splitting_mapsTo F0 (Sum.elim A.residueX A.residueT) A.topField
    (fun p a ha => by
      rcases p with l | j
      · show natLogDerivXComb hF R0 l a ∈ A.topField
        unfold natLogDerivXComb
        rw [derivation_sum_smul_apply]
        exact sum_mem fun m _ => mul_mem (SubfieldClass.ratCast_mem _ _) (hθt _ a ha)
      · exact hθt _ a ha)
    (fun p => by
      rcases p with l | j
      · exact hL0top (le_relAlgClosure _ (x_mem_frameField l))
      · exact hL0top (le_relAlgClosure _ (t_mem_frameField j)))
    (fun p => by
      rcases p with l | j
      · exact hL0top (le_relAlgClosure _ (x_mem_frameField l))
      · exact one_mem _)
    (fun p => by
      rcases p with l | j
      · exact hL0top (residueCoordAlgClosure_le_frameFieldAlgClosure (hab l).1)
      · exact hL0top (residueCoordAlgClosure_le_frameFieldAlgClosure (hbb j).1))
    E hEtop).2
  rw [← hnew] at hβ hφβ hH hDD' hLL' hphi hxt hDt
  refine ⟨R0, hR0, η₀, hη, h0, hlt, hτ4, hgap, hDt, fun l => ?_, fun j => ?_, hLL', ?_, hβ, hφβ, hH, ?_⟩
  · exact hxt (.inl l)
  · have := hxt (.inr j); simpa using this
  · rw [hphi, hφ'0, hφ0]
  · exact derivNextDefect_mem_and_le_nu_partial hStd hO A R0 hR0 hη hε (fun p => (hgap p).1) _ hDD' hLL' hDt hH

end
end Foliation.Curves.Local.ThickTowers
