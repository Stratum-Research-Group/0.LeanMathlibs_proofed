import Foliation.Curves.Local.ThickTowers.CyclicBlockBasics

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

structure LevelFieldFacts (F : MonomialFrame K) (L M : IntermediateField k Ω) : Prop where
  isMember_lower : IsThickTowerMember F L
  isMember_upper : IsThickTowerMember F M
  isPair : IsThickTowerPair F L M
  lower_le_upper : L ≤ M
  isBaseField_upper : IsBaseField F M
  exists_upper_eq_relAlgClosure : ∃ E : IntermediateField k Ω, E ≤ K ∧ M = relAlgClosure E

theorem levelFieldFacts_of_cyclicBlockBreadthConditions {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : CyclicBlockBreadthConditions F S.tieField S.φ' C m) : LevelFieldFacts F S.tieField (C.levelField S.tieField m) := by
  obtain ⟨T, hT, hTh, ⟨j, hj, hjL⟩, hTL⟩ := exists_thickTower_through_lev hH hB m le_rfl
  have hF : F.IsMonomialFrame := hH.std.2
  obtain ⟨E, hEK, hE⟩ := exists_lev_eq_relAlgClosure hH hB m le_rfl
  refine ⟨⟨T, hT, hTh, j, hj, hjL⟩, ⟨T, hT, hTh, T.numBlocks, le_rfl, hTL⟩,
    ⟨T, hT, hTh, j, T.numBlocks, hj, le_rfl, hjL, hTL⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨E, hEK, hE⟩⟩
  · have := T.L_mono F hj; rwa [hjL, hTL] at this
  · rw [hE, relAlgClosure_relAlgClosure]
  · rw [← hTL]; exact T.L_mono F (Nat.zero_le _)
  · rw [← hTL]; exact T.L_le_Ka hF hT _

theorem sub_mem_completionIn {a b : Ω} (ha : a ∈ completionIn K) (hb : b ∈ completionIn K) : a - b ∈ completionIn K := by
  unfold completionIn at *
  exact map_mem_closure₂ continuous_sub ha hb (fun x hx y hy => K.sub_mem hx hy)

theorem exists_approx_sub_and_near_derivation {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : S.IsStandard F) (hL11 : GradedLieOperatorExistsUnique F S)
    {C : CyclicBlockData Ω} {m : ℕ} (hS : CyclicBlockStructure K F S C m) {e : ℝ} (he : 0 < e)
    (heμ : ∀ i < m, e ≤ C.μ i / 2)
    (l : ℝ) (y : Ω) (hy : y ∈ K)
    (hv : (l : EReal) ≤ differentialVal (C.levelField S.tieField m) (boundedDifferential (C.levelField S.tieField m) y)) :
    ∃ a y' : Ω, a ∈ C.levelField S.tieField m ∧ a ∈ henselizationField K ∧ ((l - e : ℝ) : EReal) < addVal (y - a) ∧ y' ∈ K ∧
      ((l + S.φ' : ℝ) : EReal) < addVal (y' - S.splitDerivation (y - a)) ∧
      ((l + S.φ' : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m) (boundedDifferential (C.levelField S.tieField m) y') := by
  classical
  set M := C.levelField S.tieField m with hM
  have hO := hH.omegaFacts
  have hMF := levelFieldFacts_of_cyclicBlockBreadthConditions hH hS.1
  have hv' := hv

  rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper] at hv'
  have he' : ((l - e : ℝ) : EReal) < (l : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  have hlt : ((l - e : ℝ) : EReal) < breadth M y := lt_of_lt_of_le he' hv'
  obtain ⟨a0, ha0⟩ := lt_iSup_iff.mp hlt
  obtain ⟨E, hEK, hE⟩ := hMF.exists_upper_eq_relAlgClosure
  have hyK : y ∈ completionIn K := subset_closure hy

  obtain ⟨a, haM, haKh, ha⟩ := hO.breadth_facts.2 M E hMF.isBaseField_upper hEK hE y hyK a0 a0.2
  have hya : ((l - e : ℝ) : EReal) < addVal (y - a) := lt_of_lt_of_le ha0 ha
  have haKhat : a ∈ completionIn K := hO.henselization_completion_facts.1 haKh

  have hyaG : y - a ∈ fixedByDecompositionGroup K := by rw [hO.henselization_completion_facts.2.1]; exact sub_mem_completionIn hyK haKhat
  have hDG : S.splitDerivation (y - a) ∈ completionIn K := by
    rw [← hO.henselization_completion_facts.2.1]; intro σ hσ; exact hH.continuousExtensionMapsTo_splitDerivation σ hσ _ _ (hyaG σ hσ)

  obtain ⟨y', hy'K, hy'⟩ :=
    Metric.mem_closure_iff.mp hDG (Real.exp (-(l + S.φ'))) (Real.exp_pos _)
  have hnu' : ((l + S.φ' : ℝ) : EReal) < addVal (y' - S.splitDerivation (y - a)) := by
    rw [coe_lt_nu_iff', norm_sub_rev, ← dist_eq_norm]; exact hy'

  have hLM := hMF.lower_le_upper
  have hD := hH.splitDerivation_mem_boundedDerivations
  have hDL := hH.splitDerivation_mapsTo_tieField
  obtain ⟨N, hN, -⟩ := (hL11 hH C m hS).1 l
  have hω' : (l : EReal) ≤ differentialVal M (boundedDifferential M (y - a)) := by
    rw [boundedDifferential_sub', boundedDifferential_eq_zero_of_mem haM, sub_zero]; exact hv
  have hres : restrictForm S.tieField M (boundedDifferential S.tieField (y - a)) = boundedDifferential M (y - a) := restrictForm_boundedDifferential hLM _
  have hlift : ∀ i < m, ((l - C.μ i / 2 : ℝ) : EReal) < differentialVal S.tieField (boundedDifferential S.tieField (y - a)) := by
    intro i hi
    rw [hO.differentialVal_boundedDifferential_eq_breadth S.tieField hMF.isMember_lower]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hya (nu_le_br _ _))
    exact EReal.coe_le_coe_iff.mpr (by have := heμ i hi; linarith)
  obtain ⟨h2, -⟩ := hN _ hω' _ hres hlift
  rw [lieDerivative_boundedDifferential hD hDL, restrictForm_boundedDifferential hLM] at h2
  have h3 : ((l + S.φ' : ℝ) : EReal) ≤ differentialVal M (boundedDifferential M (y' - S.splitDerivation (y - a))) := by
    rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper]; exact le_trans hnu'.le (nu_le_br _ _)
  have hsplit : boundedDifferential M y' = boundedDifferential M (S.splitDerivation (y - a)) + boundedDifferential M (y' - S.splitDerivation (y - a)) := by
    rw [← boundedDifferential_add']; congr 1; ring
  refine ⟨a, y', haM, haKh, hya, hy'K, hnu', ?_⟩
  rw [hsplit]; exact le_trans (le_min h2 h3) (differentialVal_add M _ _)

theorem exists_cyclicSequence {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : S.IsStandard F) (hL11 : GradedLieOperatorExistsUnique F S)
    {C : CyclicBlockData Ω} {m : ℕ} (hS : CyclicBlockStructure K F S C m) {e : ℝ} (he : 0 < e)
    (heμ : ∀ i < m, e ≤ C.μ i / 2) (β : ℝ) (y0 : Ω) (hy0 : y0 ∈ K)
    (hv0 : (β : EReal) ≤ differentialVal (C.levelField S.tieField m) (boundedDifferential (C.levelField S.tieField m) y0)) :
    ∃ y a : ℕ → Ω, y 0 = y0 ∧ ∀ t : ℕ, y t ∈ K ∧ a t ∈ C.levelField S.tieField m ∧ a t ∈ henselizationField K ∧
      ((β + t * S.φ' - e : ℝ) : EReal) < addVal (y t - a t) ∧
      ((β + t * S.φ' + S.φ' : ℝ) : EReal) < addVal (y (t + 1) - S.splitDerivation (y t - a t)) ∧
      ((β + t * S.φ' : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m) (boundedDifferential (C.levelField S.tieField m) (y t)) := by
  classical
  set M := C.levelField S.tieField m with hM
  let P : ℕ → Ω → Prop := fun t z => z ∈ K ∧ ((β + t * S.φ' : ℝ) : EReal) ≤ differentialVal M (boundedDifferential M z)
  let g : ℕ → Ω → Ω × Ω := fun t z =>
    if h : P t z then
      ((exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') z h.1 h.2).choose,
       (exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') z h.1 h.2).choose_spec.choose)
    else (0, 0)
  let y : ℕ → Ω := fun t => Nat.rec (motive := fun _ => Ω) y0 (fun t z => (g t z).2) t
  have hys : ∀ t, y (t + 1) = (g t (y t)).2 := fun t => rfl
  have hP : ∀ t, P t (y t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hy0, ?_⟩
      show ((β + ((0 : ℕ) : ℝ) * S.φ' : ℝ) : EReal) ≤ differentialVal M (boundedDifferential M y0)
      simpa using hv0
    | succ t ih =>
      rw [hys]
      have hg : g t (y t) = ((exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') (y t) ih.1 ih.2).choose,
          (exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') (y t) ih.1 ih.2).choose_spec.choose) :=
        dif_pos ih
      rw [hg]
      obtain ⟨_, _, _, hy'K, _, hv'⟩ :=
        (exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') (y t) ih.1 ih.2).choose_spec.choose_spec
      refine ⟨hy'K, ?_⟩
      have e1 : (β + ((t + 1 : ℕ) : ℝ) * S.φ') = β + t * S.φ' + S.φ' := by push_cast; ring
      show ((β + ((t + 1 : ℕ) : ℝ) * S.φ' : ℝ) : EReal) ≤ _
      rw [e1]; exact hv'
  refine ⟨y, fun t => (g t (y t)).1, rfl, fun t => ?_⟩
  have h := hP t
  have hg : g t (y t) = ((exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') (y t) h.1 h.2).choose,
      (exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') (y t) h.1 h.2).choose_spec.choose) := dif_pos h
  obtain ⟨haM, haKh, hya, _, hnu', _⟩ :=
    (exists_approx_sub_and_near_derivation hH hL11 hS he heμ (β + t * S.φ') (y t) h.1 h.2).choose_spec.choose_spec
  refine ⟨h.1, ?_, ?_, ?_, ?_, h.2⟩
  · dsimp only; rw [hg]; exact haM
  · dsimp only; rw [hg]; exact haKh
  · dsimp only; rw [hg]; exact hya
  · dsimp only; rw [hys, hg]; exact hnu'

end

end

end Foliation.Curves.Local.ThickTowers
