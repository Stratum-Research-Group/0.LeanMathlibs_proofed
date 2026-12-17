import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NearPairWordEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

namespace TowerData
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

theorem toRingHom_mem_extendablePoints_of_mem_levelSet {Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {l : ℕ} (hQ : Q ∈ D.levelSet l) {L : ℕ} (hL : L + 1 = 5 * l) :
    toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L + 1)) := by
  have hQ' := hQ
  simp only [levelSet, Set.mem_ofPred_eq] at hQ'
  rw [hL]
  exact hQ'

theorem zero_pow_add_eval₂_lowerOrderPolys_eq_zero (hq : 0 < p ^ TH.D) {r : Fin (1 + n + n + nA)} (h : nearLowerTerms TH r = fun _ => 0) (π : S.𝒜.R (D.j 5) →+* Ω)
    (z : Fin (e + e) → Ω) : ∀ l, (0 : Fin e → Ω) l ^ (p ^ TH.D) + eval₂ (evalPoint π z) 0 (D.Lo' r l) = 0 := by
  intro l
  rw [D.lowerOrderPolys_eq_zero_of_nearLowerTerms_eq_zero h l]
  simp [zero_pow hq.ne']

theorem isClose_thetaAction_thetaAction_add (hq : 0 < p ^ TH.D) : ∀ Q ∈ D.levelSet 3, ∀ s c, (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖c i‖₊ ≤ D.ρ) →
    D.IsClose (D.thetaAction true c (D.thetaAction true s Q)) (D.thetaAction true (s + c) Q) := by
  intro Q hQ s c hs hc
  have hQExt14 := D.toRingHom_mem_extendablePoints_of_mem_levelSet hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.toRingHom_thetaAction (b := true) (by norm_num) hQExt14 hs
  have h1' : toRingHom D.sameElementsBase (D.thetaAction true s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.toRingHom_thetaAction (b := true) (s := c) (by norm_num) h1' hc
  obtain ⟨e3, -⟩ := D.toRingHom_thetaAction (b := true) (s := s + c) (by norm_num) hQExt14 (D.nnnorm_add_le_radius hs hc)
  obtain ⟨h, π, hπ, hπQ⟩ := D.exists_mem_centredPoints_of_mem_levelSet hQ (by norm_num)
  have hnear := D.near h π hπ (nearIndexAdd n nA) (Fin.append s c) 0 (D.nnnorm_append_le_radius hs hc) (fun _ => by simp)
    (D.zero_pow_add_eval₂_lowerOrderPolys_eq_zero hq (by funext l; simp [nearLowerTerms, nearIndexAdd, Fin.append_left]) π _)
  rw [evalWord_nearPairLeft_nearIndexAdd, evalWord_nearPairRight_nearIndexAdd, hπQ] at hnear
  refine (D.isClose_and_isClose_of_isCloseInChart _ _ ?_ ?_).1
  · rw [e2, e1, e3]; exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 (D.levelSet_succ_subset 2 hQ)
    have hsQ : D.thetaAction true s Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 ((D.thetaAction_familyAction_axisAction_mem_levelSet 2 (by norm_num) Q hQ).1 true s hs)
    rw [((D.thetaAction_familyAction_axisAction_apply_eq Q hQ1 i f hf).1 true (s + c) (D.nnnorm_add_le_radius hs hc)),
      ((D.thetaAction_familyAction_axisAction_apply_eq _ hsQ i f hf).1 true c hc), ((D.thetaAction_familyAction_axisAction_apply_eq Q hQ1 i f hf).1 true s hs)]

theorem isClose_thetaAction_familyAction_comm : ∀ Q ∈ D.levelSet 3, ∀ t s s', (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s' i‖₊ ≤ D.ρ) → D.ExtendsWithPsiConstraint t Q s s' →
    D.IsClose (D.thetaAction true s (D.familyAction true t Q)) (D.familyAction true t (D.thetaAction true s' Q)) := by
  intro Q hQ t s s' hs hs' hP
  obtain ⟨π, hπ, h, hπQ, hcon⟩ := hP
  have hQExt14 := D.toRingHom_mem_extendablePoints_of_mem_levelSet hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.toRingHom_familyAction (b := true) (t := t) (by norm_num) hQExt14
  have h1' : toRingHom D.sameElementsBase (D.familyAction true t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.toRingHom_thetaAction (b := true) (s := s) (by norm_num) h1' hs
  obtain ⟨e3, h3⟩ := D.toRingHom_thetaAction (b := true) (s := s') (by norm_num) hQExt14 hs'
  have h3' : toRingHom D.sameElementsBase (D.thetaAction true s' Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h3
  obtain ⟨e4, -⟩ := D.toRingHom_familyAction (b := true) (t := t) (by norm_num) h3'
  have hnear := D.near h π hπ (nearIndexCommute n nA t) (Fin.append s 0) s' (D.nnnorm_append_le_radius hs (fun _ => by simp)) hs' hcon
  rw [evalWord_nearPairLeft_nearIndexCommute, evalWord_nearPairRight_nearIndexCommute, hπQ] at hnear
  refine (D.isClose_and_isClose_of_isCloseInChart _ _ ?_ ?_).1
  · rw [e2, e1, e4, e3]; exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 (D.levelSet_succ_subset 2 hQ)
    have hφQ : D.familyAction true t Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 ((D.thetaAction_familyAction_axisAction_mem_levelSet 2 (by norm_num) Q hQ).2.1 true t)
    have hΘQ : D.thetaAction true s' Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 ((D.thetaAction_familyAction_axisAction_mem_levelSet 2 (by norm_num) Q hQ).1 true s' hs')
    rw [((D.thetaAction_familyAction_axisAction_apply_eq _ hΘQ i f hf).2.1 true t), ((D.thetaAction_familyAction_axisAction_apply_eq Q hQ1 i f hf).1 true s' hs'),
      ((D.thetaAction_familyAction_axisAction_apply_eq _ hφQ i f hf).1 true s hs), ((D.thetaAction_familyAction_axisAction_apply_eq Q hQ1 i f hf).2.1 true t)]

theorem isClose_thetaAction_familyAction_commutator : ∀ Q ∈ D.levelSet 5, ∀ t s s', (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s' i‖₊ ≤ D.ρ) → D.ExtendsWithPsiConstraint t Q s s' →
    D.IsClose Q (D.thetaAction false s' (D.familyAction false t (D.thetaAction true s (D.familyAction true t Q)))) := by
  intro Q hQ t s s' hs hs' hP
  obtain ⟨π, hπ, h, hπQ, hcon⟩ := hP
  have hQExt24 := D.toRingHom_mem_extendablePoints_of_mem_levelSet hQ (L := 24) (by norm_num)
  obtain ⟨e1, h1⟩ := D.toRingHom_familyAction (b := true) (t := t) (by norm_num) hQExt24
  have h1' : toRingHom D.sameElementsBase (D.familyAction true t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (23 + 1)) := h1
  obtain ⟨e2, h2⟩ := D.toRingHom_thetaAction (b := true) (s := s) (by norm_num) h1' hs
  have h2' : toRingHom D.sameElementsBase (D.thetaAction true s (D.familyAction true t Q)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (22 + 1)) := h2
  obtain ⟨e3, h3⟩ := D.toRingHom_familyAction (b := false) (t := t) (by norm_num) h2'
  have h3' : toRingHom D.sameElementsBase (D.familyAction false t (D.thetaAction true s (D.familyAction true t Q))) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (21 + 1)) := h3
  obtain ⟨e4, -⟩ := D.toRingHom_thetaAction (b := false) (s := s') (by norm_num) h3' hs'
  have hcon' : ∀ l, s' l ^ (p ^ TH.D) + eval₂ (evalPoint π (Fin.append s 0)) s' (D.Lo' (nearIndexCommutator n nA t) l) = 0 := by
    intro l; rw [D.lowerOrderPolys_nearIndexCommutator, ← D.lowerOrderPolys_nearIndexCommute]; exact hcon l
  have hnear := D.near h π hπ (nearIndexCommutator n nA t) (Fin.append s 0) s' (D.nnnorm_append_le_radius hs (fun _ => by simp)) hs' hcon'
  rw [evalWord_nearPairLeft_nearIndexCommutator, evalWord_nearPairRight_nearIndexCommutator, hπQ] at hnear
  refine (D.isClose_and_isClose_of_isCloseInChart _ _ ?_ ?_).2
  · rw [e4, e3, e2, e1]; exact hnear
  · intro i f hf
    have hQ4 := (D.thetaAction_familyAction_axisAction_mem_levelSet 4 (by norm_num) Q hQ)
    have hA := hQ4.2.1 true t
    have hB := (D.thetaAction_familyAction_axisAction_mem_levelSet 3 (by norm_num) _ hA).1 true s hs
    have hC := (D.thetaAction_familyAction_axisAction_mem_levelSet 2 (by norm_num) _ hB).2.1 false t
    have hQ1 : Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 (D.levelSet_succ_subset 2 (D.levelSet_succ_subset 3 (D.levelSet_succ_subset 4 hQ)))
    have hA1 : D.familyAction true t Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 (D.levelSet_succ_subset 2 (D.levelSet_succ_subset 3 hA))
    have hB1 : D.thetaAction true s (D.familyAction true t Q) ∈ D.levelSet 1 := D.levelSet_succ_subset 1 (D.levelSet_succ_subset 2 hB)
    have hC1 : D.familyAction false t (D.thetaAction true s (D.familyAction true t Q)) ∈ D.levelSet 1 := D.levelSet_succ_subset 1 hC
    rw [((D.thetaAction_familyAction_axisAction_apply_eq _ hC1 i f hf).1 false s' hs'), ((D.thetaAction_familyAction_axisAction_apply_eq _ hB1 i f hf).2.1 false t),
      ((D.thetaAction_familyAction_axisAction_apply_eq _ hA1 i f hf).1 true s hs), ((D.thetaAction_familyAction_axisAction_apply_eq Q hQ1 i f hf).2.1 true t)]

theorem isClose_thetaAction_axisAction_comm (hq : 0 < p ^ TH.D) : ∀ Q ∈ D.levelSet 3, ∀ l s c, (∀ i, ‖s i‖₊ ≤ D.ρ) → ‖c‖₊ ≤ D.ρ →
    D.IsClose (D.thetaAction true s (D.axisAction l c Q)) (D.axisAction l c (D.thetaAction true s Q)) := by
  intro Q hQ l s c hs hc
  have hQExt14 := D.toRingHom_mem_extendablePoints_of_mem_levelSet hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.toRingHom_axisAction (l := l) (by norm_num) hQExt14 hc
  have h1' : toRingHom D.sameElementsBase (D.axisAction l c Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.toRingHom_thetaAction (b := true) (s := s) (by norm_num) h1' hs
  obtain ⟨e3, h3⟩ := D.toRingHom_thetaAction (b := true) (s := s) (by norm_num) hQExt14 hs
  have h3' : toRingHom D.sameElementsBase (D.thetaAction true s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h3
  obtain ⟨e4, -⟩ := D.toRingHom_axisAction (l := l) (by norm_num) h3' hc
  obtain ⟨h, π, hπ, hπQ⟩ := D.exists_mem_centredPoints_of_mem_levelSet hQ (by norm_num)
  have hnear := D.near h π hπ (nearIndexLetter n nA l) (Fin.append s fun _ => c) 0 (D.nnnorm_append_le_radius hs fun _ => hc) (fun _ => by simp)
    (D.zero_pow_add_eval₂_lowerOrderPolys_eq_zero hq (by funext l'; simp [nearLowerTerms, nearIndexLetter, Fin.append_right]) π _)
  rw [evalWord_nearPairLeft_nearIndexLetter, evalWord_nearPairRight_nearIndexLetter, hπQ] at hnear
  refine (D.isClose_and_isClose_of_isCloseInChart _ _ ?_ ?_).1
  · rw [e2, e1, e4, e3]; exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 (D.levelSet_succ_subset 2 hQ)
    have hAQ : D.axisAction l c Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 ((D.thetaAction_familyAction_axisAction_mem_levelSet 2 (by norm_num) Q hQ).2.2 l c hc)
    have hΘQ : D.thetaAction true s Q ∈ D.levelSet 1 := D.levelSet_succ_subset 1 ((D.thetaAction_familyAction_axisAction_mem_levelSet 2 (by norm_num) Q hQ).1 true s hs)
    rw [((D.thetaAction_familyAction_axisAction_apply_eq _ hΘQ i f hf).2.2 l c hc), ((D.thetaAction_familyAction_axisAction_apply_eq Q hQ1 i f hf).1 true s hs),
      ((D.thetaAction_familyAction_axisAction_apply_eq _ hAQ i f hf).1 true s hs), ((D.thetaAction_familyAction_axisAction_apply_eq Q hQ1 i f hf).2.2 l c hc)]

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
