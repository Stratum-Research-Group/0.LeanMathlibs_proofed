import Desingularization.WeakFactorization.ToricTowers.TowerHypotheses
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem fold_pair_steps {S : WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} (good : Finset ℤ × ℕ → Prop)
    (step : ∀ (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K)) (p : Finset ℤ × ℕ), good p →
      (∀ J ∈ done, ∃ Sg' : Finset ℤ, ∃ w' : ℕ, J = pulledGradedIdeal S T Sg' w') →
      TowerInvariant S T r T1 done [] → ∃ T2 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, TowerInvariant S T r T2 (pulledGradedIdeal S T p.1 p.2 :: done) [])
    (l : List (Finset ℤ × ℕ)) (hl : ∀ p ∈ l, good p) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
    (hd : ∀ J ∈ done, ∃ Sg' : Finset ℤ, ∃ w' : ℕ, J = pulledGradedIdeal S T Sg' w')
    (h : TowerInvariant S T r T1 done []) :
    ∃ T2 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, TowerInvariant S T r T2 (l.map (fun p => pulledGradedIdeal S T p.1 p.2) ++ done) [] := by
  induction l with
  | nil => exact ⟨T1, by simpa using h⟩
  | cons p l ih =>
    obtain ⟨T2, hT2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    have hd2 : ∀ J ∈ l.map (fun p => pulledGradedIdeal S T p.1 p.2) ++ done,
        ∃ Sg' : Finset ℤ, ∃ w' : ℕ, J = pulledGradedIdeal S T Sg' w' := by
      intro J hJ
      rcases List.mem_append.1 hJ with hJ | hJ
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hJ
        exact ⟨q.1, q.2, rfl⟩
      · exact hd J hJ
    obtain ⟨T3, hT3⟩ := step T2 _ p (hl p (by simp)) hd2 hT2
    exact ⟨T3, by rw [List.map_cons, List.cons_append]; exact hT3⟩

theorem fold_subset_steps {S : WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} (done : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
    (good : Finset ℤ → Prop)
    (step : ∀ (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K)) (Sg : Finset ℤ), good Sg →
      (∀ J ∈ doneS, ∃ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card ∧ J = towerWeightSumIdeal S T r Sg') →
      TowerInvariant S T r T1 done doneS → ∃ T2 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, TowerInvariant S T r T2 done (towerWeightSumIdeal S T r Sg :: doneS))
    (l : List (Finset ℤ)) (hl : ∀ p ∈ l, good p) (hg : ∀ p, good p → p ⊆ S.weights ∧ p.card + r = S.weights.card)
    (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
    (hd : ∀ J ∈ doneS, ∃ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card ∧ J = towerWeightSumIdeal S T r Sg')
    (h : TowerInvariant S T r T1 done doneS) :
    ∃ T2 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, TowerInvariant S T r T2 done (l.map (towerWeightSumIdeal S T r) ++ doneS) := by
  induction l with
  | nil => exact ⟨T1, by simpa using h⟩
  | cons p l ih =>
    obtain ⟨T2, hT2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    have hd2 : ∀ J ∈ l.map (towerWeightSumIdeal S T r) ++ doneS,
        ∃ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card ∧ J = towerWeightSumIdeal S T r Sg' := by
      intro J hJ
      rcases List.mem_append.1 hJ with hJ | hJ
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hJ
        obtain ⟨hsub, hcard⟩ := hg q (hl q (List.mem_cons_of_mem p hq))
        exact ⟨q, hsub, hcard, rfl⟩
      · exact hd J hJ
    obtain ⟨T3, hT3⟩ := step T2 _ p (hl p (by simp)) hd2 hT2
    exact ⟨T3, by rw [List.map_cons, List.cons_append]; exact hT3⟩

end

section
variable (k : Type u) [Field k] [PerfectField k]

theorem hypothesis_step_of_stages (hSt : InitialInvariant k) (hP : PrincipalizationStep k) (hSum : SumIdealStep k) (hF : HypothesisAdvances k) : LevelStep' k := by
  intro K L iK iKk iL iLk S T r hAdm hCoh hNorm hr hReg hOff hOver hTor hGood
  have hH : TowerHypotheses S T r := ⟨hAdm, hCoh, hNorm, hr, hReg, hOff, hOver, hTor, hGood⟩
  
  have hsubs : ∀ Sg, Sg ∈ (S.weights.powerset.filter (fun Sg => Sg.card + r = S.weights.card)).toList ↔
      Sg ⊆ S.weights ∧ Sg.card + r = S.weights.card := by
    intro Sg; simp
  have hpairs : ∀ p : Finset ℤ × ℕ, p ∈ ((S.weights.powerset.filter (fun Sg => Sg.card + r = S.weights.card)) ×ˢ
      Finset.range S.bound).toList ↔ p.1 ⊆ S.weights ∧ p.1.card + r = S.weights.card ∧ p.2 < S.bound := by
    intro p; simp [and_assoc]
  
  obtain ⟨T2, hT2⟩ := fold_pair_steps (S := S) (T := T) (r := r)
    (fun p => p.1 ⊆ S.weights ∧ p.1.card + r = S.weights.card ∧ p.2 < S.bound)
    (fun T1 done p hp hd hinv => hP K L S T r T1 done [] p.1 p.2 hH hp.1 hp.2.1 hp.2.2 hd rfl hinv)
    _ (fun p hp => (hpairs p).1 hp) T [] (by simp) (hSt K L S T r hH)
  set done := ((((S.weights.powerset.filter (fun Sg => Sg.card + r = S.weights.card)) ×ˢ
      Finset.range S.bound).toList).map (fun p => pulledGradedIdeal S T p.1 p.2) ++ []) with hdone_def
  have hdone : ∀ J ∈ done, ∃ Sg' : Finset ℤ, ∃ w' : ℕ, J = pulledGradedIdeal S T Sg' w' := by
    intro J hJ
    rw [hdone_def, List.append_nil] at hJ
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hJ
    exact ⟨q.1, q.2, rfl⟩
  have hall : ∀ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card → ∀ w < S.bound,
      pulledGradedIdeal S T Sg' (w : ℤ) ∈ done := by
    intro Sg' hsub hcard w hw
    rw [hdone_def, List.append_nil]
    exact List.mem_map.2 ⟨(Sg', w), (hpairs _).2 ⟨hsub, hcard, hw⟩, rfl⟩
  
  obtain ⟨T3, hT3⟩ := fold_subset_steps (S := S) (T := T) (r := r) done
    (fun Sg => Sg ⊆ S.weights ∧ Sg.card + r = S.weights.card)
    (fun T1 doneS Sg hg hd hinv => hSum K L S T r T1 done doneS Sg hH hg.1 hg.2 hdone hall hd hinv)
    _ (fun Sg hSg => (hsubs Sg).1 hSg) (fun _ hp => hp) T2 [] (by simp) hT2
  
  have hG : S.AllLevelsGood T3.last T3.lastDivisor (r + 1) := by
    refine hF K L S T r T3 done _ hH hT3 ?_
    intro Sg hsub hcard
    refine ⟨fun w hw => hall Sg hsub hcard w hw, ?_⟩
    rw [List.append_nil]
    exact List.mem_map.2 ⟨Sg, (hsubs Sg).2 ⟨hsub, hcard⟩, rfl⟩
  obtain ⟨hlen, hcent, hregs, hoffs, hover, htoric, -, -, htrack⟩ := hT3
  refine ⟨T3, hlen, hcent, hregs, hoffs, hover, ?_, hG, htoric⟩
  intro x hx R hR hdom
  obtain ⟨-, -, -, -, -, -, W, -⟩ := htrack x hx R hR hdom
  exact ⟨W⟩

end

end Desingularization.WeakFactorization.ToricTowers
