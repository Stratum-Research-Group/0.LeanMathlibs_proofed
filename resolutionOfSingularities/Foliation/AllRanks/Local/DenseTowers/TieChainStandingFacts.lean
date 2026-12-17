import Foliation.AllRanks.Local.DenseTowers.ChartSplittingComposed
import Foliation.AllRanks.Local.DenseTowers.SplittingFieldsInThickTower
import Foliation.Curves.Local.ThickTowers.FixedSplittingStandingFacts

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

structure TieChainData (F : MonomialFrame K) (D : Derivation k Ω Ω) : Type u where
  φ : ℝ
  derivation_mem_bounded : D ∈ Curves.Local.Derivations.boundedDerivations k Ω
  hφ : derivationOrder D = (φ : EReal)
  tower : BlockTower Ω
  tower_isTower : tower.IsBlockTower F
  tower_thick : tower.IsThick F
  tieLength : ℕ
  tieLength_le : tieLength ≤ tower.numBlocks
  tie_mem_baseField : ∀ p : tower.Index, p.1.val < tieLength → tower.elemAt p ∈ K
  tie_blockLength_eq_one : ∀ b : Fin tower.numBlocks, b.val < tieLength → tower.blockLen b = 1
  derivationOrderOn_tieField_eq : derivationOrderOn (tower.stageField F tieLength) (fun h => D h) = (φ : EReal)
  τ : ℝ
  hτ : 0 < τ
  φ' : ℝ
  xResidue : Fin F.valueRank → Ω
  tResidue : Fin F.residueTrdeg → Ω
  conditions_of_tieLength_eq_zero : tieLength = 0 → φ = 0 ∧ φ' = 0 ∧
    (∀ l, xResidue l ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.valueCoord l) / F.valueCoord l - xResidue l)) ∧
    (∀ j, tResidue j ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.residueCoord j) - tResidue j))
  conditions_of_tieLength_pos : 0 < tieLength → (derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h) ≠ ⊤ →
      ((φ + τ : ℝ) : EReal) = derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h)) ∧
    breadth (tower.stageField F (tieLength - 1)) (singletonBlockElem tower (tieLength - 1)) = ((-φ' : ℝ) : EReal)
  chartTower : BlockTower Ω
  chartTower_maxThick : chartTower.IsMaximalThick F
  tieLength_le_chartTower : tieLength ≤ chartTower.numBlocks
  chartTower_tie_eq : ∀ b : Fin chartTower.numBlocks, b.val < tieLength → chartTower.blockLen b = 1 ∧ singletonBlockElem chartTower b = singletonBlockElem tower b
  natChart : TowerChart F chartTower
  natChart_isChart : natChart.IsTowerChart
  natChart_eta_lt : natChart.totalGap < ((τ / 4 : ℝ) : EReal)

namespace TieChainData
variable {F : MonomialFrame K} {D : Derivation k Ω Ω} (X : TieChainData F D)

def fixedSplitting : Derivation k Ω Ω := by
  classical exact
  if X.tieLength = 0 then splitDerivationNoTie X.natChart X.xResidue X.tResidue D else splitDerivationTie X.natChart X.tieLength (singletonBlockElem X.tower (X.tieLength - 1)) D

def toCyclicBlockSetting : CyclicBlockSetting K := ⟨X.tower.stageField F X.tieLength, X.fixedSplitting, X.φ', X.τ / 2⟩

end TieChainData

def AdaptedTowerData.toTieChainData {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D) :
    TieChainData F D :=
  { φ := A.φ, derivation_mem_bounded := A.derivation_mem_bounded, hφ := A.hφ, tower := A.tower, tower_isTower := A.maxThick.1,
    tower_thick := A.maxThick.2.1, tieLength := A.tieLength, tieLength_le := A.tieLength_le, tie_mem_baseField := A.tie_mem_baseField, tie_blockLength_eq_one := A.tie_blockLength_eq_one,
    derivationOrderOn_tieField_eq := A.derivationOrderOn_tieField_eq, τ := A.τ, hτ := A.hτ, φ' := A.φ', xResidue := A.xResidue, tResidue := A.tResidue,
    conditions_of_tieLength_eq_zero := A.conditions_of_tieLength_eq_zero, conditions_of_tieLength_pos := A.conditions_of_tieLength_pos, chartTower := A.chartTower, chartTower_maxThick := A.chartTower_maxThick,
    tieLength_le_chartTower := A.tieLength_le_chartTower, chartTower_tie_eq := A.chartTower_tie_eq, natChart := A.natChart, natChart_isChart := A.natChart_isChart, natChart_eta_lt := A.natChart_eta_lt }

theorem AdaptedTowerData.toTieChainData_toCyclicBlockSetting {F : MonomialFrame K} {D : Derivation k Ω Ω}
    (A : AdaptedTowerData F D) : A.toTieChainData.toCyclicBlockSetting = A.toCyclicBlockSetting := rfl

theorem TieChainData.standingFacts_toCyclicBlockSetting {F : MonomialFrame K} {D : Derivation k Ω Ω} (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F)
    (hO : DifferentialFormFacts K F) (X : TieChainData F D) : SplittingHypotheses F X.toCyclicBlockSetting := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  have hF : F.IsMonomialFrame := hStd.2
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have hset : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hL15 := hO.maxThickTower_facts
  have hL10 := hCF.logDerivations_free
  have hL14 := hCF.monomial_phi_bounds
  set η : ℝ := X.natChart.totalGap.toReal with hηdef
  have hη : X.natChart.totalGap = (η : EReal) :=
    (EReal.coe_toReal (ne_top_of_lt X.natChart_eta_lt) (eta_ne_bot X.natChart)).symm
  have hηlt : η < X.τ / 4 := by
    have h := X.natChart_eta_lt; rw [hη] at h; exact EReal.coe_lt_coe_iff.mp h
  have key : X.fixedSplitting ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ (∀ a ∈ X.tower.stageField F X.tieLength, X.fixedSplitting a ∈ X.tower.stageField F X.tieLength) ∧
      derivationOrder X.fixedSplitting = (X.φ' : EReal) := by
    by_cases hi0 : X.tieLength = 0
    · obtain ⟨hφ0, hφ'0, hab, hbb⟩ := X.conditions_of_tieLength_eq_zero hi0
      have hDp : X.fixedSplitting = splitDerivationNoTie X.natChart X.xResidue X.tResidue D := by unfold fixedSplitting; rw [if_pos hi0]
      have H : SplittingHypothesesBase D F (Sum.elim X.xResidue X.tResidue) X.φ X.τ := by
        refine ⟨hF, X.hφ, hφ0, ?_, X.hτ, ?_, derivation_mapsTo_frameFieldAlgClosure_of_residues _ ?_⟩
        · have := X.derivationOrderOn_tieField_eq; rw [hi0] at this; exact this
        · rintro (l | j)
          · exact (hab l).2
          · simpa using (hbb j).2
        · rintro (l | j)
          · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hab l).1
          · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hbb j).1
      obtain ⟨-, -, -, -, -, hstab, hphi⟩ := lowComponentBase_and_splitDerivationBase H
        (BaseDualFrame.ofChart hF hL10 hL15 hB X.chartTower_maxThick X.natChart X.natChart_isChart hset hL14 η hη) hηlt D
        (le_phi_sub_self D _)
      rw [← splitDerivationNoTie_eq_natFrameSplitting hF hL10 hL15 hB X.chartTower_maxThick X.natChart X.natChart_isChart hset hL14 η hη] at hstab hphi
      have hL : X.tower.stageField F X.tieLength = frameFieldAlgClosure F := by rw [hi0]; rfl
      rw [hDp]
      refine ⟨mem_boundedDerivations_iff_exists_le_phi.mpr ⟨0, le_of_eq hphi.symm⟩, fun a ha => ?_, by rw [hphi, hφ'0]⟩
      rw [hL] at ha ⊢; exact hstab a ha
    · have hi : 0 < X.tieLength := Nat.pos_of_ne_zero hi0
      have hm : X.tieLength - 1 < X.tower.numBlocks := by have := X.tieLength_le; omega
      have hmn : X.tieLength - 1 < X.chartTower.numBlocks := by have := X.tieLength_le_chartTower; omega
      have hq : X.tower.blockLen ⟨X.tieLength - 1, hm⟩ = 1 := X.tie_blockLength_eq_one _ (by simp; omega)
      have hw := elt_eq_singletonBlockElem hm hq
      obtain ⟨hqn, hwn0⟩ := X.chartTower_tie_eq ⟨X.tieLength - 1, hmn⟩ (by simp; omega)
      have hwn : ∀ t, X.chartTower.generator ⟨X.tieLength - 1, hmn⟩ t = singletonBlockElem X.tower (X.tieLength - 1) := fun t => by
        rw [elt_eq_singletonBlockElem hmn hqn t]; exact hwn0
      have hii : X.tieLength - 1 + 1 = X.tieLength := by omega
      have hLeq : ∀ m ≤ X.tieLength, X.tower.stageField F m = X.chartTower.stageField F m :=
        level_eq_of_same_tie X.tower X.chartTower X.tieLength X.tieLength_le X.tieLength_le_chartTower X.tie_blockLength_eq_one (fun b hb => (X.chartTower_tie_eq b hb).1)
          (fun m hm => (X.chartTower_tie_eq ⟨m, by have := X.tieLength_le_chartTower; omega⟩ hm).2)
      have hLi : relAlgClosureAdjoin (X.tower.stageField F (X.tieLength - 1)) {singletonBlockElem X.tower (X.tieLength - 1)} = X.tower.stageField F X.tieLength := by
        rw [relAlgClosureAdjoin_singleton_eq_L_succ hm hq hw, hii]
      have hbr := (X.conditions_of_tieLength_pos hi).2
      have hbrn : breadth (X.chartTower.stageField F (X.tieLength - 1)) (singletonBlockElem X.tower (X.tieLength - 1)) = ((-X.φ' : ℝ) : EReal) := by
        rw [← hLeq (X.tieLength - 1) (by omega)]; exact hbr
      have H : SplittingHypothesesAdjoin D (X.tower.stageField F (X.tieLength - 1)) (singletonBlockElem X.tower (X.tieLength - 1)) X.φ X.φ' X.τ := by
        refine ⟨X.hφ, ?_, ?_, X.hτ, hbr, ?_, derivation_mapsTo_relAlgClosureAdjoin_of_tie _ _⟩
        · rw [hLi]; exact X.derivationOrderOn_tieField_eq
        · by_cases htop : derivationOrderOn (X.tower.stageField F (X.tieLength - 1)) (fun h => D h) = ⊤
          · rw [htop]; exact le_top
          · rw [← (X.conditions_of_tieLength_pos hi).1 htop]
        · have h5 := derivationOrderOn_tieDerivation_eq_of_maxThick hF hO.valueGroup_facts hB hCF.truncations_regularLocal hCF.exists_chart_meeting_requirements hL10 hL14 hL15 X.chartTower_maxThick hmn hqn
            hwn hbrn
          rw [← hLeq (X.tieLength - 1) (by omega)] at h5
          exact h5
      have hDp : X.fixedSplitting = splitDerivationTie X.natChart X.tieLength (singletonBlockElem X.tower (X.tieLength - 1)) D := by
        unfold fixedSplitting; rw [if_neg hi0]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hstab, hphi⟩ := lowComponent_and_splitDerivation_adjoin H
        (AlgebraicSplitFrame.ofChartOver hF X.natChart X.chartTower_maxThick X.natChart_isChart hL10 hL14 hL15 hB η hη (X.tieLength - 1)
          hmn.le (X.tower.stageField F (X.tieLength - 1)) (hLeq (X.tieLength - 1) (by omega)).symm) hηlt D (le_phi_sub_self D _)
      rw [← (splitDerivationTie_eq_splitFrameSplittingAt hF X.natChart X.chartTower_maxThick X.natChart_isChart hL10 hL14 hL15 hB η hη X.tieLength hmn.le
        (X.tower.stageField F (X.tieLength - 1)) (hLeq (X.tieLength - 1) (by omega)).symm (singletonBlockElem X.tower (X.tieLength - 1)) D).1]
        at hstab hphi
      rw [hDp]
      refine ⟨mem_boundedDerivations_iff_exists_le_phi.mpr ⟨X.φ', le_of_eq hphi.symm⟩, fun a ha => ?_, hphi⟩
      rw [← hLi] at ha ⊢; exact hstab a ha
  obtain ⟨hDD, hDL, hphi⟩ := key

  obtain ⟨E, hEK, hE⟩ := exists_le_relAlgClosure_eq_tower_L hF (X.tower.trunc X.tieLength X.tieLength_le)
    (fun p => X.tie_mem_baseField ⟨Fin.castLE X.tieLength_le p.1, p.2⟩ p.1.2) X.tieLength
  rw [BlockTower.trunc_L F X.tower X.tieLength X.tieLength_le X.tieLength le_rfl] at hE
  exact ⟨hStd, hO,
    ⟨X.tower.trunc X.tieLength X.tieLength_le, BlockTower.trunc_isTower F X.tower X.tieLength X.tieLength_le X.tower_isTower,
      BlockTower.trunc_thick F X.tower X.tieLength X.tieLength_le X.tower_thick, BlockTower.trunc_L F X.tower X.tieLength X.tieLength_le X.tieLength le_rfl,
      fun j t => X.tie_mem_baseField ⟨Fin.castLE X.tieLength_le j, t⟩ j.2⟩,
    ⟨E, hEK, hE⟩, hDD, hDL, hphi, half_pos X.hτ⟩

theorem AdaptedTowerData.standingFacts_toCyclicBlockSetting {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F)
    (hO : DifferentialFormFacts K F) (D : Derivation k Ω Ω) (A : AdaptedTowerData F D) : SplittingHypotheses F A.toCyclicBlockSetting :=
  A.toTieChainData.standingFacts_toCyclicBlockSetting hStd hCF hO

end

end Foliation.AllRanks.Local.DenseTowers
