import Foliation.Curves.Local.ThickTowers.SmallChartAndDefect

open Foliation.Curves.Local.Derivations

universe u
namespace Foliation.Curves.Local.ThickTowers
noncomputable section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k Ω Ω}

theorem charZero_of_std (hStd : IsStandardFramedSetup K F) : CharZero Ω := by
  have : CharZero k := hStd.1.1
  exact charZero_of_injective_algebraMap (algebraMap k Ω).injective

def extendTopDerivation (A : AdaptedTowerData F D) (Dsh : Derivation k A.topField A.topField) : Derivation k Ω Ω := by
  classical exact
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : A.topField, θ a = (Dsh a : Ω) then h.choose else 0

theorem extendTopDerivation_mem_and_phi_le (hL15 : MaxThickTowerDerivationStructure K F) (A : AdaptedTowerData F D) (Dsh : Derivation k A.topField A.topField)
    (hDsh : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω))) :
    extendTopDerivation A Dsh ∈ Derivations.boundedDerivations k Ω ∧ (∀ a : A.topField, extendTopDerivation A Dsh a = (Dsh a : Ω)) ∧
      (∀ a ∈ A.topField, extendTopDerivation A Dsh a ∈ A.topField) ∧
      ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrder (D - extendTopDerivation A Dsh) ∧
      ((A.φ + A.τ : ℝ) : EReal) ≤ derivationOrder (D - extendTopDerivation A Dsh) := by
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : A.topField, θ a = (Dsh a : Ω) :=
    ((hL15.2.2.1 A.tower A.isMaxThick).1 ((Algebra.linearMap A.topField Ω).compDer Dsh)).exists
  have hspec : extendTopDerivation A Dsh ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : A.topField, extendTopDerivation A Dsh a = (Dsh a : Ω) := by
    unfold extendTopDerivation; rw [dif_pos hex]; exact hex.choose_spec
  have hmem : D - extendTopDerivation A Dsh ∈ Derivations.boundedDerivations k Ω := sub_mem A.mem_boundedDerivations hspec.1
  have hphi : derivationOrder (D - extendTopDerivation A Dsh) = derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)) := by
    rw [(hL15.2.2.1 A.tower A.isMaxThick).2 _ hmem]
    congr 1; funext a; rw [Derivation.sub_apply, hspec.2 a]
  refine ⟨hspec.1, hspec.2, fun a ha => ?_, hphi ▸ hDsh, ?_⟩
  · have := hspec.2 ⟨a, ha⟩; rw [this]; exact (Dsh ⟨a, ha⟩).2
  · rw [hphi]; exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hDsh

theorem sH_congr_of_eqOn_lt {L : IntermediateField k Ω} {E : Derivation k Ω Ω} {φ' : ℝ} {C : CyclicBlockData Ω}
    {μ μ' ε ε' : ℕ → ℝ} {m : ℕ} (hμ : ∀ l < m, μ l = μ' l) (hε : ∀ l < m, ε l = ε' l) :
    CyclicLieEstimate F L E φ' C μ ε m → CyclicLieEstimate F L E φ' C μ' ε' m := by
  intro H l hl; rw [← hμ l hl, ← hε l hl]; exact H l hl

theorem towerIndexedLieEstimate_mono (A : AdaptedTowerData F D) {E : Derivation k Ω Ω} {μf εf : Fin A.tower.numBlocks → ℝ} {μ ε : ℝ}
    (H : A.TowerIndexedLieEstimate E μf εf) (hμ : ∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → μ ≤ μf b)
    (hε : ∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → ε ≤ εf b) :
    A.TowerIndexedLieEstimate E (fun _ => μ) (fun _ => ε) := by
  intro p hip ω h1 h2
  have h2' : A.tower.breadthAt F p - ((εf p.1 : ℝ) : EReal) < differentialVal A.tieField ω :=
    lt_of_le_of_lt (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr (hε p.1 hip))) h2
  refine le_trans ?_ (H p hip ω h1 h2')
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith [hμ p.1 hip]))

theorem towerIndexedLieEstimate_adaptedMin_of_phi_sub_dp (A : AdaptedTowerData F D) (hAd : IsAdaptedTower A) (hS : A.toCyclicBlockSetting.IsStandard F)
    (hL9 : CyclicLieEstimateStableUnderSplittingChange F A.toCyclicBlockSetting) (E : Derivation k Ω Ω) (hβ : E - A.splitDerivation ∈ boundedDerivationsKilling A.tieField)
    (hφβ : ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (E - A.splitDerivation)) :
    A.TowerIndexedLieEstimate E (fun _ => adaptedMinMu A) (fun _ => adaptedMinEps A) := by
  have hSj := A.isAdapted_iff_cyclicBlockStructure.mp hAd
  have h := hL9 hS A.toCyclicBlockData (A.tower.numBlocks - A.tieLength) hSj (E - A.splitDerivation) hβ hφβ
  have e : A.toCyclicBlockSetting.splitDerivation + (E - A.splitDerivation) = E := by show A.splitDerivation + (E - A.splitDerivation) = E; abel
  rw [e] at h
  have h2 : A.TowerIndexedLieEstimate E (fun b => min (A.μ b) (A.τ / 2 / 2)) (fun b => min (A.ε b) (A.τ / 2 / 2)) := by
    rw [A.towerIndexedLieEstimate_iff_cyclicLieEstimate]
    refine sH_congr_of_eqOn_lt ?_ ?_ h
    · intro l hl
      have hlt : A.tieLength + l < A.tower.numBlocks := by omega
      rw [A.liftToCyclicBlocks_of_lt _ hlt, A.toCyclicBlockData_μ hlt]; rfl
    · intro l hl
      have hlt : A.tieLength + l < A.tower.numBlocks := by omega
      rw [A.liftToCyclicBlocks_of_lt _ hlt, A.toCyclicBlockData_ε hlt]; rfl
  obtain ⟨-, -, -, hm, he⟩ := adaptedMinMu_adaptedMinEps_bounds A
  exact towerIndexedLieEstimate_mono A h2 hm he

theorem range_y_eq_singletonBlockElem_of_q_eq_one {T : BlockTower Ω} {b : ℕ} (hb : b < T.numBlocks) (hq : T.blockLen ⟨b, hb⟩ = 1) :
    Set.range (T.generator ⟨b, hb⟩) = {singletonBlockElem T b} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    have ht : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
    subst ht
    simp [singletonBlockElem, hb, hq]
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [hz]; simp [singletonBlockElem, hb, hq]

theorem relAlgClosureAdjoin_singletonBlockElem_eq_tieField (A : AdaptedTowerData F D) (hi : 0 < A.tieLength) :
    relAlgClosureAdjoin (A.tower.stageField F (A.tieLength - 1)) {singletonBlockElem A.tower (A.tieLength - 1)} = A.tieField := by
  have hlt : A.tieLength - 1 < A.tower.numBlocks := by have := A.tieLength_le; omega
  have hq : A.tower.blockLen ⟨A.tieLength - 1, hlt⟩ = 1 := A.tieBlock_card_eq_one ⟨A.tieLength - 1, hlt⟩ (by simp; omega)
  show _ = A.tower.stageField F A.tieLength
  have e : A.tieLength = (A.tieLength - 1) + 1 := by omega
  rw [e, A.tower.L_succ_of_lt F hlt, range_y_eq_singletonBlockElem_of_q_eq_one hlt hq, ← e]

theorem tn_L_eq_of_le (A : AdaptedTowerData F D) : ∀ m ≤ A.tieLength, A.splitTower.stageField F m = A.tower.stageField F m
  | 0, _ => rfl
  | m + 1, hm => by
    have h1 : m < A.tower.numBlocks := by have := A.tieLength_le; omega
    have h2 : m < A.splitTower.numBlocks := by have := A.tieLength_le_splitTower; omega
    have htie := A.splitTower_tie ⟨m, h2⟩ (by simp; omega)
    have hqT : A.tower.blockLen ⟨m, h1⟩ = 1 := A.tieBlock_card_eq_one ⟨m, h1⟩ (by simp; omega)
    rw [A.splitTower.L_succ_of_lt F h2, A.tower.L_succ_of_lt F h1, tn_L_eq_of_le A m (by omega),
      range_y_eq_singletonBlockElem_of_q_eq_one h2 htie.1, range_y_eq_singletonBlockElem_of_q_eq_one h1 hqT]
    congr 2
    exact htie.2

section Case1
variable {ι ι' : Type*}

theorem algebraicSplitFrame_splitting_bounds (hStd : IsStandardFramedSetup K F) (A : AdaptedTowerData F D)
    (H : SplittingHypothesesAdjoin D (A.tower.stageField F (A.tieLength - 1)) (singletonBlockElem A.tower (A.tieLength - 1)) A.φ A.φ' A.τ)
    (F0 : AlgebraicSplitFrame k Ω ι' (A.tower.stageField F (A.tieLength - 1))) (hF0 : F0.η < A.τ / 4)
    (E : Derivation k Ω Ω) (hE : ((A.φ + A.τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    let w := singletonBlockElem A.tower (A.tieLength - 1)
    let Lm := A.tower.stageField F (A.tieLength - 1)
    (∀ p ∈ F0.lowIndices, ((A.φ + A.τ : ℝ) : EReal) ≤ addVal (E (F0.ξ p) / F0.normalizer p)) ∧
    ((A.φ + 3 * A.τ / 4 : ℝ) : EReal) ≤ derivationOrder (lowComponent F0 E) ∧
    derivationOrder (E - lowComponent F0 E) = (A.φ : EReal) ∧
    derivationOrderOn (relAlgClosureAdjoin Lm {w}) (fun h => (E - lowComponent F0 E) h) = (A.φ : EReal) ∧
    (∀ a ∈ Lm, (E - lowComponent F0 E) a = 0) ∧
    (∀ x, (E - lowComponent F0 E) x = splitFactor F0 E w * splitDerivation F0 E w x) ∧
    splitFactor F0 E w ≠ 0 ∧ addVal (splitFactor F0 E w) = ((A.φ - A.φ' : ℝ) : EReal) ∧
    (∀ a ∈ Lm, splitDerivation F0 E w a = 0) ∧ splitDerivation F0 E w w = 1 ∧
    (∀ h ∈ relAlgClosureAdjoin Lm {w}, splitDerivation F0 E w h ∈ relAlgClosureAdjoin Lm {w}) ∧
    derivationOrder (splitDerivation F0 E w) = (A.φ' : EReal) := by
  haveI := charZero_of_std hStd
  exact lowComponent_and_splitDerivation_adjoin H F0 hF0 E hE

theorem algebraicSplitFrame_splitting_stable (hStd : IsStandardFramedSetup K F) (A : AdaptedTowerData F D) (hi : 0 < A.tieLength)
    (H : SplittingHypothesesAdjoin D (A.tower.stageField F (A.tieLength - 1)) (singletonBlockElem A.tower (A.tieLength - 1)) A.φ A.φ' A.τ)
    (Fn : AlgebraicSplitFrame k Ω ι (A.tower.stageField F (A.tieLength - 1))) (hFn : Fn.η < A.τ / 4)
    (hDp : A.splitDerivation = splitDerivation Fn D (singletonBlockElem A.tower (A.tieLength - 1)))
    (F0 : AlgebraicSplitFrame k Ω ι' (A.tower.stageField F (A.tieLength - 1))) (hF0 : F0.η < A.τ / 4)
    (E : Derivation k Ω Ω) (hE : ((A.φ + A.τ : ℝ) : EReal) ≤ derivationOrder (D - E))
    (hAd : IsAdaptedTower A) (hS : A.toCyclicBlockSetting.IsStandard F) (hL9 : CyclicLieEstimateStableUnderSplittingChange F A.toCyclicBlockSetting) :
    let D'new := splitDerivation F0 E (singletonBlockElem A.tower (A.tieLength - 1))
    D'new - A.splitDerivation ∈ boundedDerivationsKilling A.tieField ∧ ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (D'new - A.splitDerivation) ∧
    A.TowerIndexedLieEstimate D'new (fun _ => adaptedMinMu A) (fun _ => adaptedMinEps A) ∧
    D'new ∈ Derivations.boundedDerivations k Ω ∧ (∀ a ∈ A.tieField, D'new a ∈ A.tieField) := by
  intro D'new
  haveI := charZero_of_std hStd
  have hst := splitDerivation_stable_adjoin H F0 Fn hF0 hFn E D hE (le_phi_sub_self D _)
  rw [← hDp, relAlgClosureAdjoin_singletonBlockElem_eq_tieField A hi] at hst
  have hτ := A.hτ
  have hφβ : ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (D'new - A.splitDerivation) :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hst.2
  have hL6 := lowComponent_and_splitDerivation_adjoin H F0 hF0 E hE
  rw [relAlgClosureAdjoin_singletonBlockElem_eq_tieField A hi] at hL6
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hLL, hphi⟩ := hL6
  refine ⟨hst.1, hφβ, towerIndexedLieEstimate_adaptedMin_of_phi_sub_dp A hAd hS hL9 D'new hst.1 hφβ, ?_, hLL⟩
  exact mem_boundedDerivations_iff_exists_le_phi.mpr ⟨A.φ', le_of_eq hphi.symm⟩

end Case1

theorem baseDualFrame_splitting_bounds (hStd : IsStandardFramedSetup K F) (A : AdaptedTowerData F D)
    (H : SplittingHypothesesBase D F (Sum.elim A.residueX A.residueT) A.φ A.τ) (F0 : BaseDualFrame F) (hF0 : F0.η < A.τ / 4)
    (E : Derivation k Ω Ω) (hE : ((A.φ + A.τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ p, ((A.φ + A.τ : ℝ) : EReal) ≤ addVal (E (F0.ξ p) / F0.normalizer p - Sum.elim A.residueX A.residueT p)) ∧
    ((A.φ + 3 * A.τ / 4 : ℝ) : EReal) ≤ derivationOrder (lowComponentBase F0 (Sum.elim A.residueX A.residueT) E) ∧
    derivationOrder (splitDerivationBase F0 (Sum.elim A.residueX A.residueT) E) = (A.φ : EReal) ∧
    derivationOrderOn (frameFieldAlgClosure F) (fun h => splitDerivationBase F0 (Sum.elim A.residueX A.residueT) E h) = (A.φ : EReal) ∧
    (∀ p, splitDerivationBase F0 (Sum.elim A.residueX A.residueT) E (Sum.elim F.valueCoord F.residueCoord p) =
      Sum.elim A.residueX A.residueT p * Sum.elim F.valueCoord (fun _ => (1 : Ω)) p) ∧
    (∀ h ∈ frameFieldAlgClosure F, splitDerivationBase F0 (Sum.elim A.residueX A.residueT) E h ∈ frameFieldAlgClosure F) ∧
    derivationOrder (splitDerivationBase F0 (Sum.elim A.residueX A.residueT) E) = ((0 : ℝ) : EReal) := by
  haveI := charZero_of_std hStd
  exact lowComponentBase_and_splitDerivationBase H F0 hF0 E hE

theorem baseDualFrame_splitting_stable (hStd : IsStandardFramedSetup K F) (A : AdaptedTowerData F D) (hi : A.tieLength = 0)
    (H : SplittingHypothesesBase D F (Sum.elim A.residueX A.residueT) A.φ A.τ)
    (Fn : BaseDualFrame F) (hFn : Fn.η < A.τ / 4) (hDp : A.splitDerivation = splitDerivationBase Fn (Sum.elim A.residueX A.residueT) D)
    (F0 : BaseDualFrame F) (hF0 : F0.η < A.τ / 4)
    (E : Derivation k Ω Ω) (hE : ((A.φ + A.τ : ℝ) : EReal) ≤ derivationOrder (D - E))
    (hAd : IsAdaptedTower A) (hS : A.toCyclicBlockSetting.IsStandard F) (hL9 : CyclicLieEstimateStableUnderSplittingChange F A.toCyclicBlockSetting) :
    let D'new := splitDerivationBase F0 (Sum.elim A.residueX A.residueT) E
    D'new - A.splitDerivation ∈ boundedDerivationsKilling A.tieField ∧ ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (D'new - A.splitDerivation) ∧
    A.TowerIndexedLieEstimate D'new (fun _ => adaptedMinMu A) (fun _ => adaptedMinEps A) ∧
    D'new ∈ Derivations.boundedDerivations k Ω ∧ (∀ a ∈ A.tieField, D'new a ∈ A.tieField) := by
  intro D'new
  haveI := charZero_of_std hStd
  have hst := splitDerivationBase_stable H F0 Fn hF0 hFn E D hE (le_phi_sub_self D _)
  rw [← hDp] at hst
  have hL : A.tieField = frameFieldAlgClosure F := by show A.tower.stageField F A.tieLength = _; rw [hi]; rfl
  have hφ' : A.φ' = 0 := (A.noTie_spec hi).2.1
  have hτ := A.hτ
  have hφβ : ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (D'new - A.splitDerivation) :=
    le_trans (EReal.coe_le_coe_iff.mpr (by rw [hφ']; linarith)) hst.2
  have hβ : D'new - A.splitDerivation ∈ boundedDerivationsKilling A.tieField := by rw [hL]; exact hst.1
  obtain ⟨-, -, -, -, -, hLL, hphi⟩ := lowComponentBase_and_splitDerivationBase H F0 hF0 E hE
  refine ⟨hβ, hφβ, towerIndexedLieEstimate_adaptedMin_of_phi_sub_dp A hAd hS hL9 D'new hβ hφβ, ?_, fun a ha => ?_⟩
  · exact mem_boundedDerivations_iff_exists_le_phi.mpr ⟨0, le_of_eq hphi.symm⟩
  · rw [hL] at ha ⊢; exact hLL a ha

theorem algebraicSplitFrame_splitting_mapsTo {ι : Type*} {B : IntermediateField k Ω} (F0 : AlgebraicSplitFrame k Ω ι B)
    (M : IntermediateField k Ω) (hθ : ∀ p ∈ F0.lowIndices, ∀ a ∈ M, F0.θ p a ∈ M)
    (hξ : ∀ p ∈ F0.lowIndices, F0.ξ p ∈ M) (hn : ∀ p ∈ F0.lowIndices, F0.normalizer p ∈ M)
    (E : Derivation k Ω Ω) (hE : ∀ a ∈ M, E a ∈ M) {w : Ω} (hw : w ∈ M) :
    (∀ a ∈ M, lowComponent F0 E a ∈ M) ∧ splitFactor F0 E w ∈ M ∧ ∀ a ∈ M, splitDerivation F0 E w a ∈ M := by
  have hlow : ∀ a ∈ M, lowComponent F0 E a ∈ M := fun a ha => by
    rw [lowComponent, frameCombination_apply]
    exact sum_mem fun p hp => mul_mem (div_mem (hE _ (hξ p hp)) (hn p hp)) (hθ p hp a ha)
  have hg : splitFactor F0 E w ∈ M := by
    rw [splitFactor, Derivation.sub_apply]; exact sub_mem (hE w hw) (hlow w hw)
  refine ⟨hlow, hg, fun a ha => ?_⟩
  rw [splitDerivation, Derivation.smul_apply, smul_eq_mul, Derivation.sub_apply]
  exact mul_mem (inv_mem hg) (sub_mem (hE a ha) (hlow a ha))

theorem baseDualFrame_splitting_mapsTo (F0 : BaseDualFrame F) (abar : Fin F.valueRank ⊕ Fin F.residueTrdeg → Ω)
    (M : IntermediateField k Ω) (hθ : ∀ p, ∀ a ∈ M, F0.θ p a ∈ M)
    (hξ : ∀ p, F0.ξ p ∈ M) (hn : ∀ p, F0.normalizer p ∈ M) (habar : ∀ p, abar p ∈ M)
    (E : Derivation k Ω Ω) (hE : ∀ a ∈ M, E a ∈ M) :
    (∀ a ∈ M, lowComponentBase F0 abar E a ∈ M) ∧ ∀ a ∈ M, splitDerivationBase F0 abar E a ∈ M := by
  have hlow : ∀ a ∈ M, lowComponentBase F0 abar E a ∈ M := fun a ha => by
    rw [lowComponentBase, frameCombination_apply]
    exact sum_mem fun p _ => mul_mem (sub_mem (div_mem (hE _ (hξ p)) (hn p)) (habar p)) (hθ p a ha)
  refine ⟨hlow, fun a ha => ?_⟩
  rw [splitDerivationBase, Derivation.sub_apply]
  exact sub_mem (hE a ha) (hlow a ha)

end
end Foliation.Curves.Local.ThickTowers
