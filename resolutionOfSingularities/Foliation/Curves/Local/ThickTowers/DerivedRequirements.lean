import Foliation.Curves.Local.ThickTowers.ChartFacts
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

inductive ChartRequirement (Ω : Type u)

  | mem (h : Ω)

  | memMonomialMul (N : ℝ) (h : Ω)

  | monomialUnit (h : Ω)

  | boundedPole (C : ℝ) (h : Ω)

  | exponentInLattice (e : ℝ)

  | positiveExponent (e : ℝ)

  | residueConstant (a : Ω)

namespace ChartRequirement

def IsAllowed (F : MonomialFrame K) (L : IntermediateField k Ω) : ChartRequirement Ω → Prop
  | mem h => h ∈ normLeOneIn L
  | memMonomialMul N h => N ∈ divisibleValueGroup K ∧ F.valuePow (-N) * h ∈ normLeOneIn L
  | monomialUnit h => h = 0 ∨ (addValReal h ∈ divisibleValueGroup K ∧ F.valuePow (-addValReal h) * h ∈ normLeOneIn L ∧ F.valuePow (addValReal h) * h⁻¹ ∈ normLeOneIn L)
  | boundedPole C h => C ∈ divisibleValueGroup K ∧ Max.max 0 (-addValReal h) ≤ C ∧ F.valuePow C * h ∈ normLeOneIn L
  | exponentInLattice e => e ∈ divisibleValueGroup K
  | positiveExponent e => e ∈ divisibleValueGroup K ∧ 0 < e
  | residueConstant a => a ∈ residueCoordAlgClosure F

def HoldsIn {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) (j : ℕ) : ChartRequirement Ω → Prop
  | mem h => h ∈ c.stageRing j
  | memMonomialMul N h => c.MemMonomialMul j N h
  | monomialUnit h => h = 0 ∨ c.IsMonomialTimesUnit j (addValReal h) h
  | boundedPole C h => c.MemRingLocalizedBounded j h ∧ F.valuePow C * h ∈ c.stageRing j ∧ C ∈ c.lattice
  | exponentInLattice e => e ∈ c.lattice
  | positiveExponent e => F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)
  | residueConstant a => a ∈ c.residueField

open Classical in

noncomputable def ringElems (F : MonomialFrame K) (L : IntermediateField k Ω) (it : ChartRequirement Ω) : Finset Ω :=
  if IsAllowed F L it then
    (match it with
      | mem h => {h}
      | memMonomialMul N h => {F.valuePow (-N) * h}
      | monomialUnit h => if h = 0 then ∅ else {F.valuePow (-addValReal h) * h, F.valuePow (addValReal h) * h⁻¹}
      | boundedPole C h => {F.valuePow C * h}
      | _ => ∅)
  else ∅

open Classical in

noncomputable def latticeExponents (F : MonomialFrame K) (L : IntermediateField k Ω) (it : ChartRequirement Ω) : Finset ℝ :=
  if IsAllowed F L it then
    (match it with
      | memMonomialMul N _ => {N}
      | monomialUnit h => if h = 0 then ∅ else {addValReal h}
      | boundedPole C _ => {C}
      | exponentInLattice e => {e}
      | _ => ∅)
  else ∅

open Classical in

noncomputable def positiveExponents (F : MonomialFrame K) (L : IntermediateField k Ω) (it : ChartRequirement Ω) : Finset ℝ :=
  if IsAllowed F L it then
    (match it with
      | memMonomialMul N _ => if N = 0 then ∅ else {|N|}
      | monomialUnit h => if h = 0 ∨ addValReal h = 0 then ∅ else {|addValReal h|}
      | boundedPole C _ => if C = 0 then ∅ else {C}
      | positiveExponent e => {e}
      | _ => ∅)
  else ∅

open Classical in

noncomputable def residueConstants (F : MonomialFrame K) (L : IntermediateField k Ω) (it : ChartRequirement Ω) : Finset Ω :=
  if IsAllowed F L it then (match it with | residueConstant a => {a} | _ => ∅) else ∅

end ChartRequirement

open ChartRequirement

abbrev ChartRequirementRules (T : BlockTower Ω) := ℕ → (T.Index → Ω × ℝ) → List (ChartRequirement Ω)

open Classical in

noncomputable def toPrimitiveRules (F : MonomialFrame K) {T : BlockTower Ω} (Q : ChartRequirementRules T) : RequirementRules T where
  required j d := (Q j d).toFinset.biUnion (ringElems F (T.stageField F j))
  latticeExponents j d := (Q j d).toFinset.biUnion (latticeExponents F (T.stageField F j))
  maxIdealExponents j d := (Q j d).toFinset.biUnion (positiveExponents F (T.stageField F j))
  residueConstants j d := (Q j d).toFinset.biUnion (residueConstants F (T.stageField F j))

section Valid
variable {F : MonomialFrame K} {T : BlockTower Ω}

theorem mem_normLeOneIn_of_mem_ringElems (L : IntermediateField k Ω) (it : ChartRequirement Ω) : ∀ z ∈ ringElems F L it, z ∈ normLeOneIn L := by
  intro z hz
  unfold ringElems at hz
  split_ifs at hz with hok
  · cases it with
    | mem h => simp at hz; subst hz; exact hok
    | memMonomialMul N h => simp at hz; subst hz; exact hok.2
    | monomialUnit h =>
      simp only at hz
      split_ifs at hz with h0
      · simp at hz
      · rcases hok with h0' | hok
        · exact absurd h0' h0
        · simp at hz; rcases hz with rfl | rfl
          · exact hok.2.1
          · exact hok.2.2
    | boundedPole C h => simp at hz; subst hz; exact hok.2.2
    | exponentInLattice e => simp at hz
    | positiveExponent e => simp at hz
    | residueConstant a => simp at hz
  · simp at hz

theorem mem_divisibleValueGroup_of_mem_latticeExponents (L : IntermediateField k Ω) (it : ChartRequirement Ω) : ∀ e ∈ latticeExponents F L it, e ∈ divisibleValueGroup K := by
  intro e he
  unfold latticeExponents at he
  split_ifs at he with hok
  · cases it with
    | mem h => simp at he
    | memMonomialMul N h => simp at he; subst he; exact hok.1
    | monomialUnit h =>
      simp only at he
      split_ifs at he with h0
      · simp at he
      · rcases hok with h0' | hok
        · exact absurd h0' h0
        · simp at he; subst he; exact hok.1
    | boundedPole C h => simp at he; subst he; exact hok.1
    | exponentInLattice e' => simp at he; subst he; exact hok
    | positiveExponent e' => simp at he
    | residueConstant a => simp at he
  · simp at he

theorem abs_mem_divisibleValueGroup {e : ℝ} (he : e ∈ divisibleValueGroup K) : |e| ∈ divisibleValueGroup K := by
  rcases abs_choice e with h | h <;> rw [h]
  · exact he
  · exact (divisibleValueGroup K).neg_mem he

theorem mem_divisibleValueGroup_pos_of_mem_positiveExponents (L : IntermediateField k Ω) (it : ChartRequirement Ω) :
    ∀ e ∈ positiveExponents F L it, e ∈ divisibleValueGroup K ∧ 0 < e := by
  intro e he
  unfold positiveExponents at he
  split_ifs at he with hok
  · cases it with
    | mem h => simp at he
    | memMonomialMul N h =>
      simp only at he
      split_ifs at he with h0
      · simp at he
      · simp at he; subst he; exact ⟨abs_mem_divisibleValueGroup hok.1, abs_pos.2 h0⟩
    | monomialUnit h =>
      simp only at he
      split_ifs at he with h0
      · simp at he
      · rw [not_or] at h0
        rcases hok with h0' | hok
        · exact absurd h0' h0.1
        · simp at he; subst he; exact ⟨abs_mem_divisibleValueGroup hok.1, abs_pos.2 h0.2⟩
    | boundedPole C h =>
      simp only at he
      split_ifs at he with h0
      · simp at he
      · simp at he; subst he
        exact ⟨hok.1, lt_of_le_of_ne (le_trans (le_max_left _ _) hok.2.1) (Ne.symm h0)⟩
    | exponentInLattice e' => simp at he
    | positiveExponent e' => simp at he; subst he; exact hok
    | residueConstant a => simp at he
  · simp at he

theorem mem_residueCoordAlgClosure_of_mem_residueConstants (L : IntermediateField k Ω) (it : ChartRequirement Ω) : ∀ a ∈ residueConstants F L it, a ∈ residueCoordAlgClosure F := by
  intro a ha
  unfold residueConstants at ha
  split_ifs at ha with hok
  · cases it with
    | residueConstant a' => simp at ha; subst ha; exact hok
    | _ => simp at ha
  · simp at ha

theorem toPrimitiveRules_isAdmissible (Q : ChartRequirementRules T) (hQ : ∀ j, DependsOnlyAbove j (Q j)) : (toPrimitiveRules F Q).IsAdmissible F := by
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d d' h; simp only [toPrimitiveRules, hQ j d d' h]
  · intro d d' h; simp only [toPrimitiveRules, hQ j d d' h]
  · intro d d' h; simp only [toPrimitiveRules, hQ j d d' h]
  · intro d d' h; simp only [toPrimitiveRules, hQ j d d' h]
  · intro j d z hz
    simp only [toPrimitiveRules, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hz
    obtain ⟨it, _, hz⟩ := hz
    exact mem_normLeOneIn_of_mem_ringElems _ it z hz
  · intro j d e he
    simp only [toPrimitiveRules, Finset.mem_biUnion] at he
    obtain ⟨it, _, he⟩ := he
    exact mem_divisibleValueGroup_of_mem_latticeExponents _ it e he
  · intro j d e he
    simp only [toPrimitiveRules, Finset.mem_biUnion] at he
    obtain ⟨it, _, he⟩ := he
    exact mem_divisibleValueGroup_pos_of_mem_positiveExponents _ it e he
  · intro j d z hz
    simp only [toPrimitiveRules, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hz
    obtain ⟨it, _, hz⟩ := hz
    exact mem_residueCoordAlgClosure_of_mem_residueConstants _ it z hz

theorem xpow_abs_mem_of_mem_normLtOneInSubalgebra (hF : F.IsMonomialFrame) (c : TowerChart F T) {N : ℝ}
    (h : N ≠ 0 → F.valuePow |N| ∈ normLtOneInSubalgebra (c.stageRing 0)) : F.valuePow |N| ∈ c.stageRing 0 := by
  by_cases h0 : N = 0
  · subst h0; rw [abs_zero, xpow_zero hF]; exact (c.stageRing 0).one_mem
  · exact (h h0).1

theorem holdsIn_of_meets_toPrimitiveRules (hF : F.IsMonomialFrame) (Q : ChartRequirementRules T) (c : TowerChart F T) (hm : (toPrimitiveRules F Q).Meets c)
    {j : ℕ} (hj : j ≤ T.numBlocks) {it : ChartRequirement Ω} (hit : it ∈ Q j c.dataPairs) (hok : IsAllowed F (T.stageField F j) it) :
    HoldsIn c j it := by
  classical
  obtain ⟨hReq, hE, hEp, hcs⟩ := hm j hj
  have hit' : it ∈ (Q j c.dataPairs).toFinset := List.mem_toFinset.2 hit
  have mReq : ∀ z ∈ ringElems F (T.stageField F j) it, z ∈ c.stageRing j := fun z hz =>
    hReq (by simp only [toPrimitiveRules, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]; exact ⟨it, hit', hz⟩)
  have mE : ∀ e ∈ latticeExponents F (T.stageField F j) it, e ∈ c.lattice := fun e he =>
    hE e (by simp only [toPrimitiveRules, Finset.mem_biUnion]; exact ⟨it, hit', he⟩)
  have mEp : ∀ e ∈ positiveExponents F (T.stageField F j) it, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := fun e he =>
    hEp e (by simp only [toPrimitiveRules, Finset.mem_biUnion]; exact ⟨it, hit', he⟩)
  have mcs : ∀ z ∈ residueConstants F (T.stageField F j) it, z ∈ c.residueField := fun z hz =>
    hcs (by simp only [toPrimitiveRules, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]; exact ⟨it, hit', hz⟩)
  cases it with
  | mem h => exact mReq h (by simp [ringElems, hok])
  | memMonomialMul N h =>
    refine ⟨mE N (by simp [latticeExponents, hok]), mReq _ (by simp [ringElems, hok]), xpow_abs_mem_of_mem_normLtOneInSubalgebra hF c fun h0 => mEp _ ?_⟩
    simp [positiveExponents, hok, h0]
  | monomialUnit h =>
    by_cases h0 : h = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, mE _ (by simp [latticeExponents, hok, h0]), mReq _ (by simp [ringElems, hok, h0]),
        mReq _ (by simp [ringElems, hok, h0]), ?_⟩
      exact xpow_abs_mem_of_mem_normLtOneInSubalgebra hF c fun hv => mEp _ (by simp [positiveExponents, hok, h0, hv])
  | boundedPole C h =>
    have hx : F.valuePow C * h ∈ c.stageRing j := mReq _ (by simp [ringElems, hok])
    have hC0 : F.valuePow C ∈ c.stageRing 0 := by
      by_cases hC : C = 0
      · subst hC; rw [xpow_zero hF]; exact (c.stageRing 0).one_mem
      · exact (mEp C (by simp [positiveExponents, hok, hC])).1
    exact ⟨⟨C, hok.1, hok.2.1, hx, hC0⟩, hx, mE C (by simp [latticeExponents, hok])⟩
  | exponentInLattice e => exact mE e (by simp [latticeExponents, hok])
  | positiveExponent e => exact mEp e (by simp [positiveExponents, hok])
  | residueConstant a => exact mcs a (by simp [residueConstants, hok])

end Valid

def withDataExponent {T : BlockTower Ω} (Q : ℝ → RequirementRules T) (γf : (T.Index → Ω × ℝ) → ℝ) (γ₀ : ℝ) : RequirementRules T where
  required j d := if j = 0 then (Q (γf d)).required 0 d else (Q γ₀).required j d
  latticeExponents j d := if j = 0 then (Q (γf d)).latticeExponents 0 d else (Q γ₀).latticeExponents j d
  maxIdealExponents j d := if j = 0 then (Q (γf d)).maxIdealExponents 0 d else (Q γ₀).maxIdealExponents j d
  residueConstants j d := if j = 0 then (Q (γf d)).residueConstants 0 d else (Q γ₀).residueConstants j d

section WithGamma
variable {F : MonomialFrame K} {T : BlockTower Ω}

theorem dependsOnlyAbove_zero {α : Sort*} (f : (T.Index → Ω × ℝ) → α) : DependsOnlyAbove 0 f := by
  intro d d' h
  have : d = d' := funext fun p => h p (Nat.zero_le _)
  rw [this]

theorem withDataExponent_isAdmissible (Q : ℝ → RequirementRules T) (hQ : ∀ γ, (Q γ).IsAdmissible F)
    (γf : (T.Index → Ω × ℝ) → ℝ) (γ₀ : ℝ) : (withDataExponent Q γf γ₀).IsAdmissible F := by
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      exact ⟨dependsOnlyAbove_zero _, dependsOnlyAbove_zero _, dependsOnlyAbove_zero _, dependsOnlyAbove_zero _⟩
    · obtain ⟨h1, h2, h3, h4⟩ := (hQ γ₀).1 j
      refine ⟨fun d d' h => ?_, fun d d' h => ?_, fun d d' h => ?_, fun d d' h => ?_⟩ <;>
        simp only [withDataExponent, hj, if_false]
      · exact h1 d d' h
      · exact h2 d d' h
      · exact h3 d d' h
      · exact h4 d d' h
  · intro j d; by_cases hj : j = 0
    · subst hj; simp only [withDataExponent, if_true]; exact (hQ _).2.1 0 d
    · simp only [withDataExponent, hj, if_false]; exact (hQ γ₀).2.1 j d
  · intro j d; by_cases hj : j = 0
    · subst hj; simp only [withDataExponent, if_true]; exact (hQ _).2.2.1 0 d
    · simp only [withDataExponent, hj, if_false]; exact (hQ γ₀).2.2.1 j d
  · intro j d; by_cases hj : j = 0
    · subst hj; simp only [withDataExponent, if_true]; exact (hQ _).2.2.2.1 0 d
    · simp only [withDataExponent, hj, if_false]; exact (hQ γ₀).2.2.2.1 j d
  · intro j d; by_cases hj : j = 0
    · subst hj; simp only [withDataExponent, if_true]; exact (hQ _).2.2.2.2 0 d
    · simp only [withDataExponent, hj, if_false]; exact (hQ γ₀).2.2.2.2 j d

theorem meets_of_meets_withDataExponent (Q : ℝ → RequirementRules T)
    (hind : ∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j)
    (γf : (T.Index → Ω × ℝ) → ℝ) (γ₀ : ℝ) (c : TowerChart F T) (hm : (withDataExponent Q γf γ₀).Meets c) :
    (Q (γf c.dataPairs)).Meets c := by
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := hm j hj
  by_cases hj0 : j = 0
  · subst hj0; simp only [withDataExponent, if_true] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  · simp only [withDataExponent, hj0, if_false] at h1 h2 h3 h4
    obtain ⟨e1, e2, e3, e4⟩ := hind (γf c.dataPairs) γ₀ j (Nat.one_le_iff_ne_zero.2 hj0)
    rw [e1, e2, e3, e4]; exact ⟨h1, h2, h3, h4⟩

theorem meets_and_of_meets_union {Q Q' : RequirementRules T} {c : TowerChart F T} (hm : (Q.union Q').Meets c) :
    Q.Meets c ∧ Q'.Meets c := by
  classical
  constructor <;> intro j hj <;> obtain ⟨h1, h2, h3, h4⟩ := hm j hj
  · refine ⟨fun z hz => h1 ?_, fun e he => h2 e ?_, fun e he => h3 e ?_, fun z hz => h4 ?_⟩ <;>
      simp [RequirementRules.union, *]
  · refine ⟨fun z hz => h1 ?_, fun e he => h2 e ?_, fun e he => h3 e ?_, fun z hz => h4 ?_⟩ <;>
      simp [RequirementRules.union, *]

theorem isAdmissible_union {Q Q' : RequirementRules T} (hQ : Q.IsAdmissible F) (hQ' : Q'.IsAdmissible F) :
    (Q.union Q').IsAdmissible F := by
  classical
  obtain ⟨a1, a2, a3, a4, a5⟩ := hQ
  obtain ⟨b1, b2, b3, b4, b5⟩ := hQ'
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d d' h; simp only [RequirementRules.union, (a1 j).1 d d' h, (b1 j).1 d d' h]
  · intro d d' h; simp only [RequirementRules.union, (a1 j).2.1 d d' h, (b1 j).2.1 d d' h]
  · intro d d' h; simp only [RequirementRules.union, (a1 j).2.2.1 d d' h, (b1 j).2.2.1 d d' h]
  · intro d d' h; simp only [RequirementRules.union, (a1 j).2.2.2 d d' h, (b1 j).2.2.2 d d' h]
  · intro j d z hz
    simp only [RequirementRules.union, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hz
    rcases hz with hz | hz
    · exact a2 j d hz
    · exact b2 j d hz
  · intro j d e he
    simp only [RequirementRules.union, Finset.mem_union] at he
    rcases he with he | he
    · exact a3 j d e he
    · exact b3 j d e he
  · intro j d e he
    simp only [RequirementRules.union, Finset.mem_union] at he
    rcases he with he | he
    · exact a4 j d e he
    · exact b4 j d e he
  · intro j d z hz
    simp only [RequirementRules.union, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hz
    rcases hz with hz | hz
    · exact a5 j d hz
    · exact b5 j d hz

end WithGamma

end Foliation.Curves.Local.ThickTowers
