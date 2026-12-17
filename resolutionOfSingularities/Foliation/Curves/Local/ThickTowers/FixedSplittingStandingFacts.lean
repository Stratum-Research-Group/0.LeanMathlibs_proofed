import Foliation.Curves.Local.ThickTowers.SmallChartSplittingAdapted
import Foliation.Curves.Local.ThickTowers.CyclicLevelFieldsInTower
import Foliation.Curves.Local.ThickTowers.GaloisActionCompletion

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def ResidueSplittingMapsIntoKhat (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ D : Derivation k Ω Ω, D ∈ Derivations.boundedDerivations k Ω → (∀ h ∈ completionIn K, D h ∈ completionIn K) →
  ∀ Tn : BlockTower Ω, Tn.IsMaximalThick F → (∀ p, Tn.elemAt p ∈ K) →
  ∀ cn : TowerChart F Tn, cn.IsTowerChart → (∀ p, cn.center p ∈ henselizationField K) →
  ∀ (abar : Fin F.valueRank → Ω) (bbar : Fin F.residueTrdeg → Ω), (∀ l, abar l ∈ residueCoordAlgClosure F ∧ abar l ∈ henselizationField K) →
    (∀ j, bbar j ∈ residueCoordAlgClosure F ∧ bbar j ∈ henselizationField K) →
  ∀ c ∈ K, splitDerivationNoTie cn abar bbar D c ∈ completionIn K

def TieElementSplittingMapsIntoKhat (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ D : Derivation k Ω Ω, D ∈ Derivations.boundedDerivations k Ω → (∀ h ∈ completionIn K, D h ∈ completionIn K) →
  ∀ Tn : BlockTower Ω, Tn.IsMaximalThick F → (∀ p, Tn.elemAt p ∈ K) →
  ∀ cn : TowerChart F Tn, cn.IsTowerChart → (∀ p, cn.center p ∈ henselizationField K) →
  ∀ (i : ℕ) (w : Ω), w ∈ K →
  ∀ c ∈ K, splitDerivationTie cn i w D c ∈ completionIn K

def ExistsChartEtaLtCentresInKh (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ Tn : BlockTower Ω, Tn.IsMaximalThick F → (∀ p, Tn.elemAt p ∈ K) → ∀ ε : ℝ, 0 < ε →
    ∃ cn : TowerChart F Tn, cn.IsTowerChart ∧ cn.totalGap < ((ε : ℝ) : EReal) ∧ ∀ p, cn.center p ∈ henselizationField K

structure TieChainSplittingData (F : MonomialFrame K) (D : Derivation k Ω Ω) : Type u where
  φ : ℝ
  mem_boundedDerivations : D ∈ Derivations.boundedDerivations k Ω
  mapsTo_completionIn : ∀ h ∈ completionIn K, D h ∈ completionIn K
  hφ : derivationOrder D = (φ : EReal)
  tower : BlockTower Ω
  tower_isTower : tower.IsBlockTower F
  tower_thick : tower.IsThick F
  tower_generator_mem_K : ∀ p, tower.elemAt p ∈ K
  tieLength : ℕ
  tieLength_le : tieLength ≤ tower.numBlocks
  tie_blockSize_eq_one : ∀ b : Fin tower.numBlocks, b.val < tieLength → tower.blockLen b = 1
  derivationOrderOn_tieTop_eq_phi : derivationOrderOn (tower.stageField F tieLength) (fun h => D h) = (φ : EReal)
  τ : ℝ
  hτ : 0 < τ
  φ' : ℝ
  residuesX : Fin F.valueRank → Ω
  residuesT : Fin F.residueTrdeg → Ω
  of_tieLength_eq_zero : tieLength = 0 → φ = 0 ∧ φ' = 0 ∧
    (∀ l, residuesX l ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.valueCoord l) / F.valueCoord l - residuesX l)) ∧
    (∀ j, residuesT j ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.residueCoord j) - residuesT j))
  of_tieLength_pos : 0 < tieLength → (derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h) ≠ ⊤ →
      ((φ + τ : ℝ) : EReal) = derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h)) ∧
    breadth (tower.stageField F (tieLength - 1)) (singletonBlockElem tower (tieLength - 1)) = ((-φ' : ℝ) : EReal)
  maxTower : BlockTower Ω
  maxTower_isMaxThick : maxTower.IsMaximalThick F
  maxTower_generator_mem_K : ∀ p, maxTower.elemAt p ∈ K
  tieLength_le_maxTower : tieLength ≤ maxTower.numBlocks
  maxTower_tie_eq : ∀ b : Fin maxTower.numBlocks, b.val < tieLength → maxTower.blockLen b = 1 ∧ singletonBlockElem maxTower b = singletonBlockElem tower b
  splittingChart : TowerChart F maxTower
  splittingChart_isChart : splittingChart.IsTowerChart
  splittingChart_eta_lt : splittingChart.totalGap < ((τ / 4 : ℝ) : EReal)
  splittingChart_centre_mem_Kh : ∀ p, splittingChart.center p ∈ henselizationField K

namespace TieChainSplittingData
variable {F : MonomialFrame K} {D : Derivation k Ω Ω} (X : TieChainSplittingData F D)

def splitDerivation : Derivation k Ω Ω := by
  classical exact
  if X.tieLength = 0 then splitDerivationNoTie X.splittingChart X.residuesX X.residuesT D else splitDerivationTie X.splittingChart X.tieLength (singletonBlockElem X.tower (X.tieLength - 1)) D

def toCyclicBlockSetting : CyclicBlockSetting K := ⟨X.tower.stageField F X.tieLength, X.splitDerivation, X.φ', X.τ / 2⟩

end TieChainSplittingData

def AdaptedTowerData.toTieChainSplittingData {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D) :
    TieChainSplittingData F D :=
  { φ := A.φ, mem_boundedDerivations := A.mem_boundedDerivations, mapsTo_completionIn := A.mapsTo_khat, hφ := A.hφ, tower := A.tower, tower_isTower := A.isMaxThick.1,
    tower_thick := A.isMaxThick.2.1, tower_generator_mem_K := A.elem_mem, tieLength := A.tieLength, tieLength_le := A.tieLength_le, tie_blockSize_eq_one := A.tieBlock_card_eq_one,
    derivationOrderOn_tieTop_eq_phi := A.derivationOrderOn_tieField_eq, τ := A.τ, hτ := A.hτ, φ' := A.φ', residuesX := A.residueX, residuesT := A.residueT,
    of_tieLength_eq_zero := A.noTie_spec, of_tieLength_pos := A.tie_spec, maxTower := A.splitTower, maxTower_isMaxThick := A.splitTower_isMaxThick, maxTower_generator_mem_K := A.splitTower_elem_mem,
    tieLength_le_maxTower := A.tieLength_le_splitTower, maxTower_tie_eq := A.splitTower_tie, splittingChart := A.splitChart, splittingChart_isChart := A.splitChart_isChart, splittingChart_eta_lt := A.splitChart_eta_lt,
    splittingChart_centre_mem_Kh := A.splitChart_centre_mem_kh }

theorem AdaptedTowerData.toTieChainSplittingData_toCyclicBlockSetting {F : MonomialFrame K} {D : Derivation k Ω Ω}
    (A : AdaptedTowerData F D) : A.toTieChainSplittingData.toCyclicBlockSetting = A.toCyclicBlockSetting := rfl

theorem frameField_le_K {F : MonomialFrame K} (hF : F.IsMonomialFrame) : frameField F ≤ K := by
  rw [frameField, IntermediateField.adjoin_le_iff]
  rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩)
  · exact hF.valueCoord_mem l
  · exact hF.residueCoord_mem j

theorem exists_le_relAlgClosure_eq_tower_L {F : MonomialFrame K} (hF : F.IsMonomialFrame) (T : BlockTower Ω) (hK : ∀ p, T.elemAt p ∈ K) :
    ∀ m, ∃ E : IntermediateField k Ω, E ≤ K ∧ T.stageField F m = relAlgClosure E
  | 0 => ⟨frameField F, frameField_le_K hF, rfl⟩
  | m + 1 => by
    obtain ⟨E, hEK, hE⟩ := exists_le_relAlgClosure_eq_tower_L hF T hK m
    by_cases h : m < T.numBlocks
    · refine ⟨IntermediateField.adjoin k ((E : Set Ω) ∪ Set.range (T.generator ⟨m, h⟩)), ?_, ?_⟩
      · rw [IntermediateField.adjoin_le_iff]
        refine Set.union_subset hEK ?_
        rintro _ ⟨t, rfl⟩; exact hK ⟨⟨m, h⟩, t⟩
      · rw [BlockTower.L_succ_of_lt T F h, hE, relAlgClosureAdjoin]
        apply le_antisymm
        · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
          rw [IntermediateField.adjoin_le_iff]
          refine Set.union_subset ?_ ?_
          · exact relAlgClosure_mono (fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha))
          · exact fun a ha => Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ha))
        · apply relAlgClosure_mono
          apply IntermediateField.adjoin.mono
          exact Set.union_subset_union_left _ (Derivations.le_relAlgClosure E)
    · exact ⟨E, hEK, by rw [BlockTower.L_succ_of_not_lt T F h, hE]⟩

theorem TieChainSplittingData.toCyclicBlockSetting_isStandard_of_splittingMapsIntoKhat {F : MonomialFrame K} {D : Derivation k Ω Ω} (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F)
    (hO : DifferentialFormFacts K F) (hG0 : ResidueSplittingMapsIntoKhat K F) (hG1 : TieElementSplittingMapsIntoKhat K F) (X : TieChainSplittingData F D) : X.toCyclicBlockSetting.IsStandard F := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  have hF : F.IsMonomialFrame := hStd.2
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have hset : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hL15 := hO.maxThickTower_facts
  have hL10 := hCF.logDerivations_free
  have hL14 := hCF.monomial_phi_bounds
  set η : ℝ := X.splittingChart.totalGap.toReal with hηdef
  have hη : X.splittingChart.totalGap = (η : EReal) :=
    (EReal.coe_toReal (ne_top_of_lt X.splittingChart_eta_lt) (eta_ne_bot X.splittingChart)).symm
  have hηlt : η < X.τ / 4 := by
    have h := X.splittingChart_eta_lt; rw [hη] at h; exact EReal.coe_lt_coe_iff.mp h
  have key : X.splitDerivation ∈ Derivations.boundedDerivations k Ω ∧ (∀ a ∈ X.tower.stageField F X.tieLength, X.splitDerivation a ∈ X.tower.stageField F X.tieLength) ∧
      derivationOrder X.splitDerivation = (X.φ' : EReal) ∧ ∀ c ∈ K, X.splitDerivation c ∈ completionIn K := by
    by_cases hi0 : X.tieLength = 0
    · obtain ⟨hφ0, hφ'0, hab, hbb⟩ := X.of_tieLength_eq_zero hi0
      have hDp : X.splitDerivation = splitDerivationNoTie X.splittingChart X.residuesX X.residuesT D := by unfold TieChainSplittingData.splitDerivation; rw [if_pos hi0]
      have H : SplittingHypothesesBase D F (Sum.elim X.residuesX X.residuesT) X.φ X.τ := by
        refine ⟨hF, X.hφ, hφ0, ?_, X.hτ, ?_, derivation_mapsTo_frameFieldAlgClosure_of_residues _ ?_⟩
        · have := X.derivationOrderOn_tieTop_eq_phi; rw [hi0] at this; exact this
        · rintro (l | j)
          · exact (hab l).2
          · simpa using (hbb j).2
        · rintro (l | j)
          · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hab l).1
          · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hbb j).1
      obtain ⟨-, -, -, -, -, hstab, hphi⟩ := lowComponentBase_and_splitDerivationBase H
        (BaseDualFrame.ofChart hF hL10 hL15 hB X.maxTower_isMaxThick X.splittingChart X.splittingChart_isChart hset hL14 η hη) hηlt D
        (le_phi_sub_self D _)
      rw [← splitDerivationNoTie_eq_splitDerivationBase_ofChart hF hL10 hL15 hB X.maxTower_isMaxThick X.splittingChart X.splittingChart_isChart hset hL14 η hη] at hstab hphi
      have hL : X.tower.stageField F X.tieLength = frameFieldAlgClosure F := by rw [hi0]; rfl
      have hpos : ∀ {e : EReal}, (X.τ : EReal) ≤ e → 0 < e := fun h =>
        lt_of_lt_of_le (EReal.coe_pos.mpr X.hτ) h
      obtain ⟨hKa, hKb, -⟩ := Foliation.Curves.Local.ThickTowers.residues_mem_henselizationField_and_exists_ne_zero hO.residueField_monomial_facts hO.henselization_completion_facts hB hF D X.mapsTo_completionIn X.residuesX X.residuesT
        (fun l => ⟨(hab l).1, hpos (hab l).2⟩) (fun j => ⟨(hbb j).1, hpos (hbb j).2⟩)
      rw [hDp]
      refine ⟨mem_boundedDerivations_iff_exists_le_phi.mpr ⟨0, le_of_eq hphi.symm⟩, fun a ha => ?_, by rw [hphi, hφ'0],
        hG0 D X.mem_boundedDerivations X.mapsTo_completionIn X.maxTower X.maxTower_isMaxThick X.maxTower_generator_mem_K X.splittingChart X.splittingChart_isChart X.splittingChart_centre_mem_Kh X.residuesX X.residuesT
          hKa hKb⟩
      rw [hL] at ha ⊢; exact hstab a ha
    · have hi : 0 < X.tieLength := Nat.pos_of_ne_zero hi0
      have hm : X.tieLength - 1 < X.tower.numBlocks := by have := X.tieLength_le; omega
      have hmn : X.tieLength - 1 < X.maxTower.numBlocks := by have := X.tieLength_le_maxTower; omega
      have hq : X.tower.blockLen ⟨X.tieLength - 1, hm⟩ = 1 := X.tie_blockSize_eq_one _ (by simp; omega)
      have hw := y_eq_singletonBlockElem hm hq
      obtain ⟨hqn, hwn0⟩ := X.maxTower_tie_eq ⟨X.tieLength - 1, hmn⟩ (by simp; omega)
      have hwn : ∀ t, X.maxTower.generator ⟨X.tieLength - 1, hmn⟩ t = singletonBlockElem X.tower (X.tieLength - 1) := fun t => by
        rw [y_eq_singletonBlockElem hmn hqn t]; exact hwn0
      have hii : X.tieLength - 1 + 1 = X.tieLength := by omega
      have hLeq : ∀ m ≤ X.tieLength, X.tower.stageField F m = X.maxTower.stageField F m :=
        L_eq_of_same_singletonBlocks X.tower X.maxTower X.tieLength X.tieLength_le X.tieLength_le_maxTower X.tie_blockSize_eq_one (fun b hb => (X.maxTower_tie_eq b hb).1)
          (fun m hm => (X.maxTower_tie_eq ⟨m, by have := X.tieLength_le_maxTower; omega⟩ hm).2)
      have hLi : relAlgClosureAdjoin (X.tower.stageField F (X.tieLength - 1)) {singletonBlockElem X.tower (X.tieLength - 1)} = X.tower.stageField F X.tieLength := by
        rw [relAlgClosureAdjoin_singleton_eq_L_succ hm hq hw, hii]
      have hbr := (X.of_tieLength_pos hi).2
      have hbrn : breadth (X.maxTower.stageField F (X.tieLength - 1)) (singletonBlockElem X.tower (X.tieLength - 1)) = ((-X.φ' : ℝ) : EReal) := by
        rw [← hLeq (X.tieLength - 1) (by omega)]; exact hbr
      have H : SplittingHypothesesAdjoin D (X.tower.stageField F (X.tieLength - 1)) (singletonBlockElem X.tower (X.tieLength - 1)) X.φ X.φ' X.τ := by
        refine ⟨X.hφ, ?_, ?_, X.hτ, hbr, ?_, derivation_mapsTo_relAlgClosureAdjoin_of_tie _ _⟩
        · rw [hLi]; exact X.derivationOrderOn_tieTop_eq_phi
        · by_cases htop : derivationOrderOn (X.tower.stageField F (X.tieLength - 1)) (fun h => D h) = ⊤
          · rw [htop]; exact le_top
          · rw [← (X.of_tieLength_pos hi).1 htop]
        · have h5 := derivationOrderOn_tieDerivation_eq_of_maxThick hF hO.valueGroup_facts hB hCF.truncations_regularLocal hCF.exists_chart_meeting_requirements hL10 hL14 hL15 X.maxTower_isMaxThick hmn hqn
            hwn hbrn
          rw [← hLeq (X.tieLength - 1) (by omega)] at h5
          exact h5
      have hDp : X.splitDerivation = splitDerivationTie X.splittingChart X.tieLength (singletonBlockElem X.tower (X.tieLength - 1)) D := by
        unfold TieChainSplittingData.splitDerivation; rw [if_neg hi0]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hstab, hphi⟩ := lowComponent_and_splitDerivation_adjoin H
        (AlgebraicSplitFrame.ofChartOver hF X.splittingChart X.maxTower_isMaxThick X.splittingChart_isChart hL10 hL14 hL15 hB η hη (X.tieLength - 1)
          hmn.le (X.tower.stageField F (X.tieLength - 1)) (hLeq (X.tieLength - 1) (by omega)).symm) hηlt D (le_phi_sub_self D _)
      rw [← (splitDerivationTie_eq_splitDerivation_ofChartOver hF X.splittingChart X.maxTower_isMaxThick X.splittingChart_isChart hL10 hL14 hL15 hB η hη X.tieLength hmn.le
        (X.tower.stageField F (X.tieLength - 1)) (hLeq (X.tieLength - 1) (by omega)).symm (singletonBlockElem X.tower (X.tieLength - 1)) D).1]
        at hstab hphi
      have hwK : singletonBlockElem X.tower (X.tieLength - 1) ∈ K := by
        rw [← hw ⟨0, by omega⟩]; exact X.tower_generator_mem_K ⟨⟨X.tieLength - 1, hm⟩, ⟨0, by omega⟩⟩
      rw [hDp]
      refine ⟨mem_boundedDerivations_iff_exists_le_phi.mpr ⟨X.φ', le_of_eq hphi.symm⟩, fun a ha => ?_, hphi,
        hG1 D X.mem_boundedDerivations X.mapsTo_completionIn X.maxTower X.maxTower_isMaxThick X.maxTower_generator_mem_K X.splittingChart X.splittingChart_isChart X.splittingChart_centre_mem_Kh X.tieLength _ hwK⟩
      rw [← hLi] at ha ⊢; exact hstab a ha
  obtain ⟨hDD, hDL, hphi, hK⟩ := key
  obtain ⟨E, hEK, hE⟩ := exists_le_relAlgClosure_eq_tower_L hF X.tower X.tower_generator_mem_K X.tieLength
  exact ⟨hStd, hO,
    ⟨X.tower.trunc X.tieLength X.tieLength_le, BlockTower.trunc_isTower F X.tower X.tieLength X.tieLength_le X.tower_isTower,
      BlockTower.trunc_thick F X.tower X.tieLength X.tieLength_le X.tower_thick, BlockTower.trunc_L F X.tower X.tieLength X.tieLength_le X.tieLength le_rfl,
      fun j t => X.tower_generator_mem_K ⟨Fin.castLE X.tieLength_le j, t⟩⟩,
    ⟨E, hEK, hE⟩, hDD, hDL, hphi, fun σ hσ => gmaps_derivation hO.henselization_completion_facts hL15 X.splitDerivation hDD hK hσ, half_pos X.hτ⟩

theorem AdaptedTowerData.toCyclicBlockSetting_isStandard_of_splittingMapsIntoKhat {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F)
    (hO : DifferentialFormFacts K F) (hG0 : ResidueSplittingMapsIntoKhat K F) (hG1 : TieElementSplittingMapsIntoKhat K F) (D : Derivation k Ω Ω)
    (A : AdaptedTowerData F D) : A.toCyclicBlockSetting.IsStandard F :=
  A.toTieChainSplittingData.toCyclicBlockSetting_isStandard_of_splittingMapsIntoKhat hStd hCF hO hG0 hG1

end

end Foliation.Curves.Local.ThickTowers
