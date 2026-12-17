import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.NearWordEvaluation
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

namespace ChartTowerData
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

theorem pointRingHom_mem_extendablePoints {Q : productChartRing D.baseChart a →ₐ[k] Ω} {l : ℕ} (hQ : Q ∈ D.extendablePoints l) {L : ℕ} (hL : L + 1 = 5 * l) :
    pointRingHom D.baseIdentification Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L + 1)) := by
  have hQ' := hQ
  simp only [extendablePoints, Set.mem_ofPred_eq] at hQ'
  rw [hL]
  exact hQ'

theorem zero_pow_add_eval₂_lowerTerms_eq_zero (hq : 0 < p ^ TH.D) {r : Fin (1 + n + n + nA)} (h : nearLowerTerms TH r = fun _ => 0) (π : S.𝒜.R (D.j 5) →+* Ω)
    (z : Fin (e + e) → Ω) : ∀ l, (0 : Fin e → Ω) l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π z) 0 (D.Lo' r l) = 0 := by
  intro l
  rw [D.lowerTerms_eq_zero_of_nearLowerTerms_eq_zero h l]
  simp [zero_pow hq.ne']

theorem isClose_thetaAction_add (hq : 0 < p ^ TH.D) : ∀ Q ∈ D.extendablePoints 3, ∀ s c, (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖c i‖₊ ≤ D.ρ) →
    D.IsClose (D.thetaAction true c (D.thetaAction true s Q)) (D.thetaAction true (s + c) Q) := by
  intro Q hQ s c hs hc
  have hQExt14 := D.pointRingHom_mem_extendablePoints hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (by norm_num) hQExt14 hs
  have h1' : pointRingHom D.baseIdentification (D.thetaAction true s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (s := c) (by norm_num) h1' hc
  obtain ⟨e3, -⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (s := s + c) (by norm_num) hQExt14 (D.norm_add_le_radius hs hc)
  obtain ⟨h, π, hπ, hπQ⟩ := D.exists_centredPoint_of_mem_extendablePoints hQ (by norm_num)
  have hnear := D.near h π hπ (nearIndexThetaAdd n nA) (Fin.append s c) 0 (D.norm_append_le_radius hs hc) (fun _ => by simp)
    (D.zero_pow_add_eval₂_lowerTerms_eq_zero hq (by funext l; simp [nearLowerTerms, nearIndexThetaAdd, Fin.append_left]) π _)
  rw [evalWord_nearWordsLeft_nearIndexThetaAdd, evalWord_nearWordsRight_nearIndexThetaAdd, hπQ] at hnear
  refine (D.isClose_of_isCloseOnChart _ _ ?_ ?_).1
  · rw [e2, e1, e3]
    exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hQ)
    have hsQ : D.thetaAction true s Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).1 true s hs)
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true (s + c) (D.norm_add_le_radius hs hc)),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hsQ i f hf).1 true c hc), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true s hs)]

theorem isClose_thetaAction_familyAction_swap : ∀ Q ∈ D.extendablePoints 3, ∀ t s s', (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s' i‖₊ ≤ D.ρ) → D.SatisfiesFamilyConstraint t Q s s' →
    D.IsClose (D.thetaAction true s (D.familyAction true t Q)) (D.familyAction true t (D.thetaAction true s' Q)) := by
  intro Q hQ t s s' hs hs' hP
  obtain ⟨π, hπ, h, hπQ, hcon⟩ := hP
  have hQExt14 := D.pointRingHom_mem_extendablePoints hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.pointRingHom_phiLetterMap_eq_and_mem_level (b := true) (t := t) (by norm_num) hQExt14
  have h1' : pointRingHom D.baseIdentification (D.familyAction true t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (s := s) (by norm_num) h1' hs
  obtain ⟨e3, h3⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (s := s') (by norm_num) hQExt14 hs'
  have h3' : pointRingHom D.baseIdentification (D.thetaAction true s' Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h3
  obtain ⟨e4, -⟩ := D.pointRingHom_phiLetterMap_eq_and_mem_level (b := true) (t := t) (by norm_num) h3'
  have hnear := D.near h π hπ (nearIndexFamilySwap n nA t) (Fin.append s 0) s' (D.norm_append_le_radius hs (fun _ => by simp)) hs' hcon
  rw [evalWord_nearWordsLeft_nearIndexFamilySwap, evalWord_nearWordsRight_nearIndexFamilySwap, hπQ] at hnear
  refine (D.isClose_of_isCloseOnChart _ _ ?_ ?_).1
  · rw [e2, e1, e4, e3]
    exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hQ)
    have hφQ : D.familyAction true t Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).2.1 true t)
    have hΘQ : D.thetaAction true s' Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).1 true s' hs')
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hΘQ i f hf).2.1 true t), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true s' hs'),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hφQ i f hf).1 true s hs), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).2.1 true t)]

theorem isClose_thetaAction_familyAction_commutator : ∀ Q ∈ D.extendablePoints 5, ∀ t s s', (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s' i‖₊ ≤ D.ρ) → D.SatisfiesFamilyConstraint t Q s s' →
    D.IsClose Q (D.thetaAction false s' (D.familyAction false t (D.thetaAction true s (D.familyAction true t Q)))) := by
  intro Q hQ t s s' hs hs' hP
  obtain ⟨π, hπ, h, hπQ, hcon⟩ := hP
  have hQExt24 := D.pointRingHom_mem_extendablePoints hQ (L := 24) (by norm_num)
  obtain ⟨e1, h1⟩ := D.pointRingHom_phiLetterMap_eq_and_mem_level (b := true) (t := t) (by norm_num) hQExt24
  have h1' : pointRingHom D.baseIdentification (D.familyAction true t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (23 + 1)) := h1
  obtain ⟨e2, h2⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (s := s) (by norm_num) h1' hs
  have h2' : pointRingHom D.baseIdentification (D.thetaAction true s (D.familyAction true t Q)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (22 + 1)) := h2
  obtain ⟨e3, h3⟩ := D.pointRingHom_phiLetterMap_eq_and_mem_level (b := false) (t := t) (by norm_num) h2'
  have h3' : pointRingHom D.baseIdentification (D.familyAction false t (D.thetaAction true s (D.familyAction true t Q))) ∈
      S.𝒜.extendablePoints Ω (D.j 0) (D.j (21 + 1)) := h3
  obtain ⟨e4, -⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := false) (s := s') (by norm_num) h3' hs'
  have hcon' : ∀ l, s' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π (Fin.append s 0)) s' (D.Lo' (nearIndexFamilyCommutator n nA t) l) = 0 := by
    intro l
    rw [D.lowerTerm_groupRelationIndex_eq, ← D.lowerTerm_phiRelationIndex_eq]
    exact hcon l
  have hnear := D.near h π hπ (nearIndexFamilyCommutator n nA t) (Fin.append s 0) s' (D.norm_append_le_radius hs (fun _ => by simp)) hs' hcon'
  rw [evalWord_nearWordsLeft_nearIndexFamilyCommutator, evalWord_nearWordsRight_nearIndexFamilyCommutator, hπQ] at hnear
  refine (D.isClose_of_isCloseOnChart _ _ ?_ ?_).2
  · rw [e4, e3, e2, e1]
    exact hnear
  · intro i f hf
    have hQ4 := D.letterMaps_mem_level_of_mem_level_succ 4 (by norm_num) Q hQ
    have hA := hQ4.2.1 true t
    have hB := (D.letterMaps_mem_level_of_mem_level_succ 3 (by norm_num) _ hA).1 true s hs
    have hC := (D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) _ hB).2.1 false t
    have hQ1 : Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 (D.level_succ_subset 2 (D.level_succ_subset 3 (D.level_succ_subset 4 hQ)))
    have hA1 : D.familyAction true t Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 (D.level_succ_subset 2 (D.level_succ_subset 3 hA))
    have hB1 : D.thetaAction true s (D.familyAction true t Q) ∈ D.extendablePoints 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hB)
    have hC1 : D.familyAction false t (D.thetaAction true s (D.familyAction true t Q)) ∈ D.extendablePoints 1 := D.level_succ_subset 1 hC
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hC1 i f hf).1 false s' hs'), ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hB1 i f hf).2.1 false t),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hA1 i f hf).1 true s hs), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).2.1 true t)]

theorem isClose_thetaAction_extraLetterAction_comm (hq : 0 < p ^ TH.D) : ∀ Q ∈ D.extendablePoints 3, ∀ l s c, (∀ i, ‖s i‖₊ ≤ D.ρ) → ‖c‖₊ ≤ D.ρ →
    D.IsClose (D.thetaAction true s (D.extraLetterAction l c Q)) (D.extraLetterAction l c (D.thetaAction true s Q)) := by
  intro Q hQ l s c hs hc
  have hQExt14 := D.pointRingHom_mem_extendablePoints hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.pointRingHom_axisLetterMap_eq_and_mem_level (l := l) (by norm_num) hQExt14 hc
  have h1' : pointRingHom D.baseIdentification (D.extraLetterAction l c Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (s := s) (by norm_num) h1' hs
  obtain ⟨e3, h3⟩ := D.pointRingHom_thetaLetterMap_eq_and_mem_level (b := true) (s := s) (by norm_num) hQExt14 hs
  have h3' : pointRingHom D.baseIdentification (D.thetaAction true s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h3
  obtain ⟨e4, -⟩ := D.pointRingHom_axisLetterMap_eq_and_mem_level (l := l) (by norm_num) h3' hc
  obtain ⟨h, π, hπ, hπQ⟩ := D.exists_centredPoint_of_mem_extendablePoints hQ (by norm_num)
  have hnear := D.near h π hπ (nearIndexExtraLetter n nA l) (Fin.append s fun _ => c) 0 (D.norm_append_le_radius hs fun _ => hc)
    (fun _ => by simp)
    (D.zero_pow_add_eval₂_lowerTerms_eq_zero hq (by funext l'; simp [nearLowerTerms, nearIndexExtraLetter, Fin.append_right]) π _)
  rw [evalWord_nearWordsLeft_nearIndexExtraLetter, evalWord_nearWordsRight_nearIndexExtraLetter, hπQ] at hnear
  refine (D.isClose_of_isCloseOnChart _ _ ?_ ?_).1
  · rw [e2, e1, e4, e3]
    exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hQ)
    have hAQ : D.extraLetterAction l c Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).2.2 l c hc)
    have hΘQ : D.thetaAction true s Q ∈ D.extendablePoints 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).1 true s hs)
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hΘQ i f hf).2.2 l c hc), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true s hs),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hAQ i f hf).1 true s hs), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).2.2 l c hc)]

end ChartTowerData
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
