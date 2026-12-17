import Foliation.AllRanks.Local.Statement.RecentredCharts
import Foliation.AllRanks.Local.Recentring.RecentredChart
import Foliation.Curves.Local.ThickTowers.DerivedRequirements
namespace Foliation.AllRanks.Local.Recentring end Foliation.AllRanks.Local.Recentring

universe u

namespace Foliation.AllRanks.Local.GoodLocus
section

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def _root_.Foliation.AllRanks.Local.Recentring.recentredData (a₁ : T.Index → (T.Index → Ω × ℝ) → Ω) (d : T.Index → Ω × ℝ) : T.Index → Ω × ℝ :=
  fun p => (a₁ p d, (d p).2)

noncomputable def _root_.Foliation.AllRanks.Local.Recentring.recentringQuotient (F : MonomialFrame K) (x : Ω × ℝ) (a : Ω) : Ω := (x.1 - a) / F.valuePow x.2

def _root_.Foliation.AllRanks.Local.Recentring.RecentringApplies (F : MonomialFrame K) (T : BlockTower Ω) (p : T.Index) (x : Ω × ℝ) (a : Ω) : Prop :=
  x.1 ∈ T.stageField F p.1.val ∧ x.2 ∈ divisibleValueGroup K ∧ ((x.2 : ℝ) : EReal) < addVal (T.elemAt p - x.1) ∧ Recentring.recentringQuotient F x a ≠ 0

open Classical in
noncomputable def _root_.Foliation.AllRanks.Local.Recentring.recentringRequiredElements (F : MonomialFrame K) (a₁ : T.Index → (T.Index → Ω × ℝ) → Ω) (j : ℕ) (d : T.Index → Ω × ℝ) :
    Finset Ω :=
  Finset.univ.biUnion fun p : T.Index =>
    if p.1.val = j ∧ Recentring.RecentringApplies F T p (d p) (a₁ p d) then
      {F.valuePow (-addValReal (Recentring.recentringQuotient F (d p) (a₁ p d))) * Recentring.recentringQuotient F (d p) (a₁ p d),
        F.valuePow (addValReal (Recentring.recentringQuotient F (d p) (a₁ p d))) * (Recentring.recentringQuotient F (d p) (a₁ p d))⁻¹}
    else ∅

open Classical in
noncomputable def _root_.Foliation.AllRanks.Local.Recentring.recentringExponents (F : MonomialFrame K) (a₁ : T.Index → (T.Index → Ω × ℝ) → Ω) (j : ℕ) (d : T.Index → Ω × ℝ) :
    Finset ℝ :=
  Finset.univ.biUnion fun p : T.Index =>
    if p.1.val = j ∧ Recentring.RecentringApplies F T p (d p) (a₁ p d) then {addValReal (Recentring.recentringQuotient F (d p) (a₁ p d))} else ∅

noncomputable def _root_.Foliation.AllRanks.Local.Recentring.recentringRules (F : MonomialFrame K) (a₁ : T.Index → (T.Index → Ω × ℝ) → Ω) : RequirementRules T :=
  ⟨Recentring.recentringRequiredElements F a₁, Recentring.recentringExponents F a₁, Recentring.recentringExponents F a₁, fun _ _ => ∅⟩

def _root_.Foliation.AllRanks.Local.Recentring.rulesAtRecentredData (Q : RequirementRules T) (a₁ : T.Index → (T.Index → Ω × ℝ) → Ω) : RequirementRules T :=
  ⟨fun j d => Q.required j (Recentring.recentredData a₁ d), fun j d => Q.latticeExponents j (Recentring.recentredData a₁ d), fun j d => Q.maxIdealExponents j (Recentring.recentredData a₁ d),
    fun j d => Q.residueConstants j (Recentring.recentredData a₁ d)⟩

theorem _root_.Foliation.AllRanks.Local.Recentring.newCentre_eq_of_eqOn_above {a₁ : T.Index → (T.Index → Ω × ℝ) → Ω} (ha : ∀ p, DependsOnlyAbove p.1.val (a₁ p)) {j : ℕ}
    {d d' : T.Index → Ω × ℝ} (hdd : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) (p : T.Index) (hp : j ≤ p.1.val) :
    a₁ p d = a₁ p d' :=
  ha p d d' fun q hq => hdd q (le_trans hp hq)

theorem _root_.Foliation.AllRanks.Local.Recentring.recentredData_eq_of_eqOn_above {a₁ : T.Index → (T.Index → Ω × ℝ) → Ω} (ha : ∀ p, DependsOnlyAbove p.1.val (a₁ p)) {j : ℕ}
    {d d' : T.Index → Ω × ℝ} (hdd : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) :
    ∀ p : T.Index, j ≤ p.1.val → Recentring.recentredData a₁ d p = Recentring.recentredData a₁ d' p := by
  intro p hp
  simp only [Recentring.recentredData, Recentring.newCentre_eq_of_eqOn_above ha hdd p hp, hdd p hp]

theorem _root_.Foliation.AllRanks.Local.Recentring.rulesAtRecentredData_isAdmissible {Q : RequirementRules T} (hQ : Q.IsAdmissible F) {a₁ : T.Index → (T.Index → Ω × ℝ) → Ω}
    (ha : ∀ p, DependsOnlyAbove p.1.val (a₁ p)) : (Recentring.rulesAtRecentredData Q a₁).IsAdmissible F := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hQ
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_⟩, fun j d => h2 j _, fun j d => h3 j _, fun j d => h4 j _, fun j d => h5 j _⟩
  · intro d d' hdd; exact (h1 j).1 _ _ (Recentring.recentredData_eq_of_eqOn_above ha hdd)
  · intro d d' hdd; exact (h1 j).2.1 _ _ (Recentring.recentredData_eq_of_eqOn_above ha hdd)
  · intro d d' hdd; exact (h1 j).2.2.1 _ _ (Recentring.recentredData_eq_of_eqOn_above ha hdd)
  · intro d d' hdd; exact (h1 j).2.2.2 _ _ (Recentring.recentredData_eq_of_eqOn_above ha hdd)

theorem _root_.Foliation.AllRanks.Local.Recentring.norm_recentringQuotient_lt_one (hF : F.IsMonomialFrame) {y a a' : Ω} {ρ : ℝ} (hρ : ρ ∈ divisibleValueGroup K)
    (h1 : ((ρ : ℝ) : EReal) < addVal (y - a)) (h2 : ((ρ : ℝ) : EReal) < addVal (y - a')) :
    ‖Recentring.recentringQuotient F (a, ρ) a'‖ < 1 := by
  have h1' : ‖y - a‖ < Real.exp (-ρ) := (coe_lt_nu_iff' _ _).1 h1
  have h2' : ‖y - a'‖ < Real.exp (-ρ) := (coe_lt_nu_iff' _ _).1 h2
  have h3 : ‖a - a'‖ < Real.exp (-ρ) := by
    have e : a - a' = (y - a') + -(y - a) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2' ?_)
    rw [norm_neg]; exact h1'
  unfold Recentring.recentringQuotient
  rw [norm_div, Curves.Local.Derivations.norm_xpow_eq_exp_neg hF hρ]
  exact (div_lt_one (Real.exp_pos _)).2 h3

theorem _root_.Foliation.AllRanks.Local.Recentring.norm_eq_exp_neg_addValReal {h : Ω} (h0 : h ≠ 0) : ‖h‖ = Real.exp (-addValReal h) := by
  unfold addValReal
  rw [neg_neg, Real.exp_log (norm_pos_iff.2 h0)]

theorem _root_.Foliation.AllRanks.Local.Recentring.recentringRules_isAdmissible (hS : IsStandardFramedSetup K F) {a₁ : T.Index → (T.Index → Ω × ℝ) → Ω}
    (ha : ∀ p, DependsOnlyAbove p.1.val (a₁ p))
    (hdisc : ∀ p d, (d p).1 ∈ T.stageField F p.1.val → (((d p).2 : ℝ) : EReal) < addVal (T.elemAt p - (d p).1) →
      a₁ p d ∈ T.stageField F p.1.val ∧ (((d p).2 : ℝ) : EReal) < addVal (T.elemAt p - a₁ p d)) :
    (Recentring.recentringRules (T := T) F a₁).IsAdmissible F := by
  classical
  have hF : F.IsMonomialFrame := hS.2
  have hD1 : ∀ h : Ω, h ≠ 0 → addValReal h ∈ divisibleValueGroup K := fun h h0 => addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS.1.2.2 h0

  have key : ∀ (j : ℕ) (d d' : T.Index → Ω × ℝ), (∀ p : T.Index, j ≤ p.1.val → d p = d' p) →
      ∀ p : T.Index, p.1.val = j → d p = d' p ∧ a₁ p d = a₁ p d' := fun j d d' hdd p hp =>
    ⟨hdd p hp.ge, Recentring.newCentre_eq_of_eqOn_above ha hdd p hp.ge⟩

  have good : ∀ (p : T.Index) (d : T.Index → Ω × ℝ), Recentring.RecentringApplies F T p (d p) (a₁ p d) →
      Recentring.recentringQuotient F (d p) (a₁ p d) ∈ T.stageField F p.1.val ∧ addValReal (Recentring.recentringQuotient F (d p) (a₁ p d)) ∈ divisibleValueGroup K ∧
        0 < addValReal (Recentring.recentringQuotient F (d p) (a₁ p d)) := by
    intro p d ⟨hL, hρ, hD, h0⟩
    obtain ⟨hL1, hD1'⟩ := hdisc p d hL hD
    have hx : F.valuePow (d p).2 ∈ T.stageField F p.1.val := T.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hρ)
    refine ⟨?_, hD1 _ h0, ?_⟩
    · exact div_mem (sub_mem hL hL1) hx
    · have hlt : ‖Recentring.recentringQuotient F (d p) (a₁ p d)‖ < 1 := by
        have := Recentring.norm_recentringQuotient_lt_one (F := F) hF hρ hD hD1'
        simpa using this
      unfold addValReal
      have := Real.log_neg (norm_pos_iff.2 h0) hlt
      linarith
  refine ⟨fun j => ⟨?_, ?_, ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, fun _ _ => by simp [Recentring.recentringRules]⟩
  · intro d d' hdd
    show Recentring.recentringRequiredElements F a₁ j d = Recentring.recentringRequiredElements F a₁ j d'
    unfold Recentring.recentringRequiredElements
    congr 1; funext p
    by_cases hp : p.1.val = j
    · obtain ⟨e1, e2⟩ := key j d d' hdd p hp
      rw [e1, e2]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
  · intro d d' hdd
    show Recentring.recentringExponents F a₁ j d = Recentring.recentringExponents F a₁ j d'
    unfold Recentring.recentringExponents
    congr 1; funext p
    by_cases hp : p.1.val = j
    · obtain ⟨e1, e2⟩ := key j d d' hdd p hp
      rw [e1, e2]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
  · intro d d' hdd
    show Recentring.recentringExponents F a₁ j d = Recentring.recentringExponents F a₁ j d'
    unfold Recentring.recentringExponents
    congr 1; funext p
    by_cases hp : p.1.val = j
    · obtain ⟨e1, e2⟩ := key j d d' hdd p hp
      rw [e1, e2]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
  · intro j d x hx
    change x ∈ Recentring.recentringRequiredElements F a₁ j d at hx
    unfold Recentring.recentringRequiredElements at hx
    obtain ⟨p, -, hxp⟩ := Finset.mem_biUnion.1 hx
    split_ifs at hxp with hc
    · obtain ⟨hpj, hG⟩ := hc
      obtain ⟨hcL, hγ, hpos⟩ := good p d hG
      have h0 := hG.2.2.2
      subst hpj
      have hxL : ∀ δ ∈ divisibleValueGroup K, F.valuePow δ ∈ T.stageField F p.1.val := fun δ hδ =>
        T.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hδ)
      have hn := Recentring.norm_eq_exp_neg_addValReal h0
      rcases Finset.mem_insert.1 hxp with rfl | hx2
      · refine ⟨mul_mem (hxL _ (neg_mem hγ)) hcL, ?_⟩
        rw [norm_mul, Curves.Local.Derivations.norm_xpow_eq_exp_neg hF (neg_mem hγ), hn, ← Real.exp_add]
        simp
      · rw [Finset.mem_singleton] at hx2
        subst hx2
        refine ⟨mul_mem (hxL _ hγ) (inv_mem hcL), ?_⟩
        rw [norm_mul, Curves.Local.Derivations.norm_xpow_eq_exp_neg hF hγ, norm_inv, hn, ← Real.exp_neg, ← Real.exp_add]
        simp
    · simp at hxp
  · intro j d e he
    change e ∈ Recentring.recentringExponents F a₁ j d at he
    unfold Recentring.recentringExponents at he
    obtain ⟨p, -, hep⟩ := Finset.mem_biUnion.1 he
    split_ifs at hep with hc
    · rw [Finset.mem_singleton] at hep
      subst hep
      exact (good p d hc.2).2.1
    · simp at hep
  · intro j d e he
    change e ∈ Recentring.recentringExponents F a₁ j d at he
    unfold Recentring.recentringExponents at he
    obtain ⟨p, -, hep⟩ := Finset.mem_biUnion.1 he
    split_ifs at hep with hc
    · rw [Finset.mem_singleton] at hep
      subst hep
      exact (good p d hc.2).2
    · simp at hep

end
end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus
section

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def _root_.Foliation.AllRanks.Local.Recentring.recentredRulesFamily {K : IntermediateField k Ω} (F : MonomialFrame K) {T : BlockTower Ω} (Q : ℝ → RequirementRules T)
    (a₁ : T.Index → (T.Index → Ω × ℝ) → Ω) : ℝ → RequirementRules T :=
  fun γ => (Recentring.rulesAtRecentredData (Q γ) a₁).union (Recentring.recentringRules F a₁)

end

open Curves.Local.Derivations Curves.Local.ThickTowers Recentring

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.Recentring.recentring_at_level_of_rules (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.RecentringPreservesRules K F := by
  classical
  intro hS T hT a₁ ha hdisc Q hQ hind
  have hF : F.IsMonomialFrame := hS.2
  have hL7 : ChartRingsRegularHenselisation K F := (allStatements_of_std K F hS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨recentredRulesFamily F Q a₁, fun γ => isAdmissible_union (rulesAtRecentredData_isAdmissible (hQ γ) ha) (recentringRules_isAdmissible hS ha hdisc), ?_, ?_⟩
  · intro γ γ' j hj
    obtain ⟨e1, e2, e3, e4⟩ := hind γ γ' j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (fun d => (Q γ).required j (recentredData a₁ d) ∪ recentringRequiredElements F a₁ j d) = (fun d => (Q γ').required j (recentredData a₁ d) ∪ recentringRequiredElements F a₁ j d)
      rw [e1]
    · show (fun d => (Q γ).latticeExponents j (recentredData a₁ d) ∪ recentringExponents F a₁ j d) = (fun d => (Q γ').latticeExponents j (recentredData a₁ d) ∪ recentringExponents F a₁ j d)
      rw [e2]
    · show (fun d => (Q γ).maxIdealExponents j (recentredData a₁ d) ∪ recentringExponents F a₁ j d) = (fun d => (Q γ').maxIdealExponents j (recentredData a₁ d) ∪ recentringExponents F a₁ j d)
      rw [e3]
    · show (fun d => (Q γ).residueConstants j (recentredData a₁ d) ∪ (∅ : Finset Ω)) = (fun d => (Q γ').residueConstants j (recentredData a₁ d) ∪ (∅ : Finset Ω))
      rw [e4]
  intro γ c hc hm
  set a' : T.Index → Ω := fun p => a₁ p c.dataPairs with ha'
  set c' : TowerChart F T := Statement.recentreAll c a' with hc'
  have hL : ∀ p : T.Index, c.center p ∈ T.stageField F p.1.val := fun p => (hc.isBlockData p.1 p.2).1
  have hρ : ∀ p : T.Index, c.radius p ∈ divisibleValueGroup K := fun p => (hc.isBlockData p.1 p.2).2.1
  have hD : ∀ p : T.Index, ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p) := fun p => (hc.isBlockData p.1 p.2).2.2
  have hA : ∀ p : T.Index, a' p ∈ T.stageField F p.1.val ∧ ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - a' p) :=
    fun p => hdisc p c.dataPairs (hL p) (hD p)

  have hccv : ∀ p : T.Index, recentringQuotient F (c.dataPairs p) (a₁ p c.dataPairs) = (c.center p - a' p) / F.valuePow (c.radius p) := fun p => rfl
  have hcel1 : ∀ p : T.Index, ‖(c.center p - a' p) / F.valuePow (c.radius p)‖ < 1 := fun p =>
    norm_recentringQuotient_lt_one (F := F) hF (hρ p) (hD p) (hA p).2
  have hmu : ∀ p : T.Index, (c.center p - a' p) / F.valuePow (c.radius p) = 0 ∨
      c.IsMonomialTimesUnit p.1.val (addValReal ((c.center p - a' p) / F.valuePow (c.radius p))) ((c.center p - a' p) / F.valuePow (c.radius p)) := by
    intro p
    by_cases h0 : (c.center p - a' p) / F.valuePow (c.radius p) = 0
    · exact Or.inl h0
    right
    have hG : RecentringApplies F T p (c.dataPairs p) (a₁ p c.dataPairs) := ⟨hL p, hρ p, hD p, by rw [hccv]; exact h0⟩
    have hpJ : p.1.val ≤ T.numBlocks := p.1.isLt.le
    obtain ⟨mR, mE, mEp, -⟩ := hm p.1.val hpJ
    have hpos : 0 < addValReal ((c.center p - a' p) / F.valuePow (c.radius p)) := by
      unfold addValReal
      have := Real.log_neg (norm_pos_iff.2 h0) (hcel1 p)
      linarith
    have inReq : ∀ x ∈ ({F.valuePow (-addValReal (recentringQuotient F (c.dataPairs p) (a₁ p c.dataPairs))) * recentringQuotient F (c.dataPairs p) (a₁ p c.dataPairs),
        F.valuePow (addValReal (recentringQuotient F (c.dataPairs p) (a₁ p c.dataPairs))) * (recentringQuotient F (c.dataPairs p) (a₁ p c.dataPairs))⁻¹} : Finset Ω),
        x ∈ c.stageRing p.1.val := by
      intro x hx
      apply mR
      show x ∈ (Q γ).required p.1.val (recentredData a₁ c.dataPairs) ∪ recentringRequiredElements F a₁ p.1.val c.dataPairs
      refine Finset.mem_union_right _ ?_
      unfold recentringRequiredElements
      refine Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, ?_⟩
      rw [if_pos ⟨rfl, hG⟩]
      exact hx
    have inE : addValReal (recentringQuotient F (c.dataPairs p) (a₁ p c.dataPairs)) ∈ recentringExponents F a₁ p.1.val c.dataPairs := by
      unfold recentringExponents
      refine Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, ?_⟩
      rw [if_pos ⟨rfl, hG⟩]
      exact Finset.mem_singleton_self _
    have hLat := mE _ (Finset.mem_union_right _ inE)
    have hEp := mEp _ (Finset.mem_union_right _ inE)
    rw [hccv] at inReq hLat hEp
    refine ⟨h0, hLat, inReq _ (Finset.mem_insert_self _ _), inReq _ (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)), ?_⟩
    rw [abs_of_pos hpos]
    exact hEp.1
  have hcelR : ∀ p : T.Index, (c.center p - a' p) / F.valuePow (c.radius p) ∈ c.stageRing p.1.val := by
    intro p
    rcases hmu p with h0 | hmu
    · rw [h0]; exact zero_mem _
    · obtain ⟨hne, hγ, he, -, habs⟩ := hmu
      have hγQ := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hγ
      have hγpos : 0 < addValReal ((c.center p - a' p) / F.valuePow (c.radius p)) := by
        unfold addValReal
        have := Real.log_neg (norm_pos_iff.2 hne) (hcel1 p)
        linarith
      have hx : F.valuePow (addValReal ((c.center p - a' p) / F.valuePow (c.radius p))) ∈ c.stageRing p.1.val := by
        have := c.R_mono (Nat.zero_le p.1.val) habs
        rwa [abs_of_pos hγpos] at this
      have e : (c.center p - a' p) / F.valuePow (c.radius p) =
          F.valuePow (addValReal ((c.center p - a' p) / F.valuePow (c.radius p))) *
            (F.valuePow (-addValReal ((c.center p - a' p) / F.valuePow (c.radius p))) * ((c.center p - a' p) / F.valuePow (c.radius p))) := by
        rw [← mul_assoc, mul_comm (F.valuePow _) (F.valuePow _), xpow_neg_mul hF hγQ, one_mul]
      rw [e]
      exact Subalgebra.mul_mem _ hx he
  have hu : ∀ q : T.Index, c'.normalizedCoord q = c.normalizedCoord q + (c.center q - a' q) / F.valuePow (c.radius q) := by
    intro q
    show (T.elemAt q - a' q) / F.valuePow (c.radius q) = (T.elemAt q - c.center q) / F.valuePow (c.radius q) + (c.center q - a' q) / F.valuePow (c.radius q)
    rw [← add_div]; ring_nf
  have hd : ∀ q : T.Index, c'.normalizedCoord q - c.normalizedCoord q ∈ c.stageRing q.1.val := by
    intro q
    rw [hu, add_sub_cancel_left]
    exact hcelR q
  have hR : ∀ j, c'.stageRing j = c.stageRing j := R_eq_of_u_sub_mem_R c c' rfl hd
  have hLam : c'.logDerivations = c.logDerivations := by
    unfold TowerChart.logDerivations
    rw [hR]
    rfl
  refine ⟨?_, ?_, hR, hLam, rfl, ?_⟩
  ·
    refine ⟨hc.isBaseChart, fun j t => ?_, hc.radius_mem_lattice, fun q => ?_⟩
    · exact ⟨(hA ⟨j, t⟩).1, hρ ⟨j, t⟩, (hA ⟨j, t⟩).2⟩
    · have hRx : ∀ z : Ω, z ∈ c.ringLocalizedMonomial q.1.val → z ∈ c'.ringLocalizedMonomial q.1.val := by
        rintro z ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [hR]
        exact hn
      apply hRx
      show a' q ∈ c.ringLocalizedMonomial q.1.val
      have hsub : c.center q - a' q ∈ c.ringLocalizedMonomial q.1.val := by
        have e : F.valuePow (-c.radius q) * (c.center q - a' q) = (c.center q - a' q) / F.valuePow (c.radius q) := by
          rw [xpow_neg hF (hρ q), div_eq_mul_inv, mul_comm]
        exact TowerChart.mem_Rx_of_xpow_mul_mem_R hF c hc.isBaseChart (neg_mem (hc.radius_mem_lattice q)) (by rw [e]; exact hcelR q)
      obtain ⟨n, hn⟩ := hc.center_mem q
      obtain ⟨m, hm'⟩ := hsub
      refine ⟨n + m, ?_⟩
      have e : c.monomialProd ^ (n + m) * a' q =
          c.monomialProd ^ m * (c.monomialProd ^ n * c.center q) - c.monomialProd ^ n * (c.monomialProd ^ m * (c.center q - a' q)) := by ring
      rw [e]
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (c.monomialProd_mem_R _) _) hn)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (c.monomialProd_mem_R _) _) hm')
  ·
    intro j hj
    obtain ⟨m1, m2, m3, m4⟩ := hm j hj
    have hdat : c'.dataPairs = recentredData a₁ c.dataPairs := rfl
    rw [hdat, hR j, hR 0]
    refine ⟨fun x hx => m1 (Finset.mem_union_left _ hx), fun e he => m2 e (Finset.mem_union_left _ he),
      fun e he => m3 e (Finset.mem_union_left _ he), fun x hx => m4 (Finset.mem_union_left _ hx)⟩
  ·
    intro V hV p s s' hs hs'
    have hpJ : p.1.val ≤ T.numBlocks := p.1.isLt.le
    have hdiff : ((s' - s : T.stageField F T.numBlocks) : Ω) = (c.center p - a' p) / F.valuePow (c.radius p) := by
      have hc' : ((s' - s : T.stageField F T.numBlocks) : Ω) = (s' : Ω) - (s : Ω) := rfl
      rw [hc', hs, hs', hu]
      ring
    have hVs : ((V s' : T.stageField F T.numBlocks) : Ω) - ((V s : T.stageField F T.numBlocks) : Ω) = ((V (s' - s) : T.stageField F T.numBlocks) : Ω) := by
      rw [map_sub]; rfl
    rw [hVs]
    rcases hmu p with h0 | hmu
    · have h00 : s' - s = 0 := by
        apply Subtype.ext
        rw [hdiff, h0]
        rfl
      rw [h00, map_zero]
      exact ⟨zero_mem _, by simp⟩
    · obtain ⟨hne, hγ, he, hei, habs⟩ := hmu
      have hmuJ : c.IsMonomialTimesUnit T.numBlocks (addValReal ((s' - s : T.stageField F T.numBlocks) : Ω)) ((s' - s : T.stageField F T.numBlocks) : Ω) := by
        rw [hdiff]
        exact ⟨hne, hγ, c.R_mono hpJ he, c.R_mono hpJ hei, habs⟩
      obtain ⟨g, hg, hVg⟩ := derivation_apply_eq_mul_of_monoUnit hS hc (s' - s) hmuJ V hV
      rw [hVg, hdiff]
      refine ⟨Subalgebra.mul_mem _ (c.R_mono hpJ (hcelR p)) hg, ?_⟩
      have hg1 : ‖g‖ ≤ 1 := (TowerChart.R_subset_normLeOneIn hL7 hT hc le_rfl hg).2
      rw [norm_mul]
      calc ‖(c.center p - a' p) / F.valuePow (c.radius p)‖ * ‖g‖ ≤ ‖(c.center p - a' p) / F.valuePow (c.radius p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hg1 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hcel1 p

end Foliation.AllRanks.Local.GoodLocus
