import Foliation.Curves.Local.BoundedCase.GoodChartOfNormalisation
import Foliation.Curves.Local.BoundedCase.SnocCharts
import Foliation.AllRanks.Local.RuleLists.GradedTowerCharts
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section Rules

variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

open Classical in

noncomputable def levelZeroRules' (T : BlockTower Ω) (f g : (T.Index → Ω × ℝ) → Finset ℝ) : RequirementRules T :=
  ⟨fun _ _ => ∅, fun j d => if j = 0 then f d else ∅, fun j d => if j = 0 then g d else ∅, fun _ _ => ∅⟩

theorem levelZeroRules'_isAdmissible (f g : (T.Index → Ω × ℝ) → Finset ℝ) (hf : ∀ d, ∀ e ∈ f d, e ∈ divisibleValueGroup K)
    (hg : ∀ d, ∀ e ∈ g d, e ∈ divisibleValueGroup K ∧ 0 < e) : (levelZeroRules' T f g).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun d d' h => ?_, fun d d' h => ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have : d = d' := funext fun p => h p (Nat.zero_le _)
      rw [this]
    · simp [levelZeroRules', hj]
  · by_cases hj : j = 0
    · subst hj
      have : d = d' := funext fun p => h p (Nat.zero_le _)
      rw [this]
    · simp [levelZeroRules', hj]
  · intro j d x hx; simp [levelZeroRules'] at hx
  · intro j d e he
    by_cases hj : j = 0
    · simp only [levelZeroRules', hj, if_true] at he; exact hf d e he
    · simp [levelZeroRules', hj] at he
  · intro j d e he
    by_cases hj : j = 0
    · simp only [levelZeroRules', hj, if_true] at he; exact hg d e he
    · simp [levelZeroRules', hj] at he
  · intro j d x hx; simp [levelZeroRules'] at hx

theorem levelZeroRules'_meets {f g : (T.Index → Ω × ℝ) → Finset ℝ} {c : TowerChart F T} (h : (levelZeroRules' T f g).Meets c) :
    (∀ e ∈ f c.dataPairs, e ∈ c.lattice) ∧ ∀ e ∈ g c.dataPairs, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := by
  obtain ⟨-, h2, h3, -⟩ := h 0 (Nat.zero_le _)
  exact ⟨fun e he => h2 e (by simpa [levelZeroRules'] using he), fun e he => h3 e (by simpa [levelZeroRules'] using he)⟩

theorem requirementRules_empty_isAdmissible' : (RequirementRules.empty T).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
    intro j d <;> simp [RequirementRules.empty]

theorem exists_rules_monoUnit_of_finset' (hF : F.IsMonomialFrame) (htop : T.stageField F T.numBlocks = algClosureInCompletion K) (hD1 : ValueGroupAndRankBounds K F) (s : Finset Ω)
    (hs : ∀ h ∈ s, h ∈ algClosureInCompletion K ∧ h ≠ 0) :
    ∃ Q : RequirementRules T, Q.IsAdmissible F ∧
      ∀ c : TowerChart F T, Q.Meets c → ∀ h ∈ s, c.IsMonomialTimesUnit T.numBlocks (addValReal h) h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨RequirementRules.empty T, requirementRules_empty_isAdmissible', fun _ _ h hh => absurd hh (Finset.notMem_empty h)⟩
  | insert a s ha ih =>
    obtain ⟨Q, hQ, hm⟩ := ih fun h hh => hs h (Finset.mem_insert_of_mem hh)
    obtain ⟨haK, ha0⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨Q.union (monomialUnitRule (F := F) T a), RequirementRules.union_isAdmissible hQ
      (monomialUnitRule_isAdmissible hF htop haK ha0 (hD1.1 a ha0)), fun c hc h hh => ?_⟩
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact monomialUnitRule_meets hF ha0 (RequirementRules.meets_union_right hc)
    · exact hm c (RequirementRules.meets_union_left hc) h hh

end Rules

section Cq

variable {E : Type u} [Field E] [Algebra k E]

noncomputable def frameNegValuationSum' (S : StrictHenselianSetting k Ω E) (a : Ω) : ℝ := ∑ p : S.CoordIndex, max 0 (-addValReal (derivationToFun (S.coordDerivation p) a))

theorem isCentreBoundAdmissible_frameNegValuationSum' {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) : S.IsCentreBoundAdmissible (frameNegValuationSum' S) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hv : ∀ h : Ω, addValReal h ∈ divisibleValueGroup S.residueField := fun h => by
    by_cases h0 : h = 0
    · subst h0; simp [addValReal]
    · exact hD1.1 h h0
  have hmax : ∀ h : Ω, max 0 (-addValReal h) ∈ divisibleValueGroup S.residueField := fun h => by
    rcases le_total 0 (-addValReal h) with h1 | h1
    · rw [max_eq_right h1]; exact neg_mem (hv h)
    · rw [max_eq_left h1]; exact zero_mem _
  intro a
  refine ⟨sum_mem fun p _ => hmax _, Finset.sum_nonneg fun p _ => le_max_left _ _, fun p' _ => ?_⟩
  calc -addValReal (derivationToFun (S.coordDerivation p') a) ≤ max 0 (-addValReal (derivationToFun (S.coordDerivation p') a)) := le_max_right _ _
    _ ≤ frameNegValuationSum' S a := Finset.single_le_sum (f := fun p => max 0 (-addValReal (derivationToFun (S.coordDerivation p) a)))
        (fun p _ => le_max_left _ _) (Finset.mem_univ p')

end Cq

end Foliation.AllRanks.Local.LieAlgebroid
