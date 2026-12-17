import Foliation.Curves.Local.ThickTowers.CyclicSequenceRecursion

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem ereal_coe_add_lt_add_of_lt_of_le {a b : EReal} {x y : ℝ} (ha : (x : EReal) < a) (hb : (y : EReal) ≤ b) :
    ((x + y : ℝ) : EReal) < a + b := by
  induction a using EReal.rec with
  | bot => exact absurd ha (by simp)
  | top =>
    induction b using EReal.rec with
    | bot => exact absurd hb (by simp)
    | top => exact lt_of_lt_of_le (EReal.coe_lt_top _) (by simp)
    | coe b => exact lt_of_lt_of_le (EReal.coe_lt_top _) (by simp)
  | coe a =>
    induction b using EReal.rec with
    | bot => exact absurd hb (by simp)
    | top => exact lt_of_lt_of_le (EReal.coe_lt_top _) (by simp)
    | coe b =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      rw [EReal.coe_lt_coe_iff] at ha; rw [EReal.coe_le_coe_iff] at hb; linarith

theorem ereal_coe_add_le_add {a b : EReal} {x y : ℝ} (ha : (x : EReal) ≤ a) (hb : (y : EReal) ≤ b) :
    ((x + y : ℝ) : EReal) ≤ a + b := by
  rw [EReal.coe_add]; exact add_le_add ha hb

theorem lt_differentialVal_add {M : IntermediateField k Ω} {c : EReal} {ω ω' : BoundedDifferentials M}
    (h : c < differentialVal M ω) (h' : c < differentialVal M ω') : c < differentialVal M (ω + ω') :=
  lt_of_lt_of_le (lt_min h h') (differentialVal_add M ω ω')

theorem lt_differentialVal_sum {M : IntermediateField k Ω} {c : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → BoundedDifferentials M) (h : ∀ i ∈ s, (c : EReal) < differentialVal M (f i)) :
    (c : EReal) < differentialVal M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, differentialVal_zero]; exact EReal.coe_lt_top c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_differentialVal_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem addValReal_neg' (a : Ω) : addValReal (-a) = addValReal a := by simp [addValReal]

theorem addValReal_inv' (a : Ω) : addValReal a⁻¹ = - addValReal a := by simp [addValReal, norm_inv, Real.log_inv]

def GrClassesIndependent (M : IntermediateField k Ω) (ω : ℕ → BoundedDifferentials M) (lam : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ (h : ℕ → Ω) (l : ℝ), (∃ t < n, h t ≠ 0) →
    (∀ t < n, h t ≠ 0 → addVal (h t) + (lam t : EReal) = l) →
    differentialVal M (∑ t ∈ Finset.range n, h t • ω t) ≤ l

theorem differentialVal_le_of_grClassesIndependent {M : IntermediateField k Ω} {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ} {n : ℕ}
    (hG : GrClassesIndependent M ω lam n) {t : ℕ} (ht : t < n) : differentialVal M (ω t) ≤ lam t := by
  classical
  have := hG (fun s => if s = t then 1 else 0) (lam t) ⟨t, ht, by simp⟩ (by
    intro s _ hs
    have : s = t := by by_contra h; simp [h] at hs
    subst this; simp [nu_eq_neg_log_norm (one_ne_zero (α := Ω))])
  simpa [ite_smul, Finset.sum_ite_eq', Finset.mem_range, ht] using this

theorem grClassesIndependent_zero (M : IntermediateField k Ω) (ω : ℕ → BoundedDifferentials M) (lam : ℕ → ℝ) :
    GrClassesIndependent M ω lam 0 := by
  intro h l ⟨t, ht, _⟩; omega

theorem grClassesIndependent_one {M : IntermediateField k Ω} {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ}
    (h0 : differentialVal M (ω 0) = lam 0) : GrClassesIndependent M ω lam 1 := by
  intro h l ⟨t, ht, hne⟩ hl
  have t0 : t = 0 := by omega
  subst t0
  rw [Finset.sum_range_one, differentialVal_smul M _ hne, h0, hl 0 ht hne]

theorem isGradedIndependent_of_grClassesIndependent {M : IntermediateField k Ω} {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ} {n : ℕ}
    (hG : GrClassesIndependent M ω lam n) (hge : ∀ t < n, (lam t : EReal) ≤ differentialVal M (ω t)) :
    IsGradedIndependent M (fun i : Fin n => ω i) := by
  classical
  have hv : ∀ t < n, differentialVal M (ω t) = lam t := fun t ht => le_antisymm (differentialVal_le_of_grClassesIndependent hG ht) (hge t ht)
  intro s h l hs H
  obtain ⟨t0, ht0⟩ := hs
  obtain ⟨h0, hl0⟩ := H t0 ht0
  rw [hv t0 t0.isLt, nu_eq_neg_log_norm h0, ← EReal.coe_add] at hl0
  subst hl0
  let h' : ℕ → Ω := fun t => if ht : t < n then (if (⟨t, ht⟩ : Fin n) ∈ s then h ⟨t, ht⟩ else 0)
    else 0
  have hh' : ∀ i : Fin n, h' i = if i ∈ s then h i else 0 := fun i => by simp [h', i.isLt]
  have hsum : ∑ t ∈ Finset.range n, h' t • ω t = ∑ i ∈ s, h i • ω i := by
    rw [Finset.sum_range (fun t => h' t • ω t)]
    simp only [hh', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [← hsum]
  apply hG
  · exact ⟨t0, t0.isLt, by rw [hh' t0, if_pos ht0]; exact h0⟩
  · intro t ht hne
    have hne' := hne
    simp only [h', dif_pos ht] at hne'
    by_cases hts : (⟨t, ht⟩ : Fin n) ∈ s
    · rw [if_pos hts] at hne'
      obtain ⟨_, hl⟩ := H _ hts
      rw [hv t ht] at hl
      simp only [h', dif_pos ht, if_pos hts]
      exact hl
    · rw [if_neg hts] at hne'; exact absurd rfl hne'

theorem le_finrank_of_grClassesIndependent {F : MonomialFrame K} (hO : DifferentialFormFacts K F) {M : IntermediateField k Ω}
    (hM : IsThickTowerMember F M) {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ} {n : ℕ}
    (hG : GrClassesIndependent M ω lam n) (hge : ∀ t < n, (lam t : EReal) ≤ differentialVal M (ω t)) :
    n ≤ Module.finrank Ω (BoundedDifferentials M) := by
  have hv : ∀ t < n, differentialVal M (ω t) = lam t := fun t ht => le_antisymm (differentialVal_le_of_grClassesIndependent hG ht) (hge t ht)
  have hne : ∀ i : Fin n, ω i ≠ 0 := by
    intro i h0
    have := hv i i.isLt
    rw [h0, differentialVal_zero] at this
    exact EReal.coe_ne_top _ this.symm
  exact (hO.orthogonal_of_independent_classes M hM n (fun i => ω i) hne (isGradedIndependent_of_grClassesIndependent hG hge)).2.2

theorem exists_maximal_grClassesIndependent {F : MonomialFrame K} (hO : DifferentialFormFacts K F) {M : IntermediateField k Ω}
    (hM : IsThickTowerMember F M) {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ}
    (hge : ∀ t, (lam t : EReal) ≤ differentialVal M (ω t)) (h0 : differentialVal M (ω 0) = lam 0) :
    ∃ q : ℕ, 1 ≤ q ∧ GrClassesIndependent M ω lam q ∧ ¬ GrClassesIndependent M ω lam (q + 1) := by
  classical
  have hex : ∃ n, ¬ GrClassesIndependent M ω lam n := ⟨Module.finrank Ω (BoundedDifferentials M) + 1, fun hG => by
    have := le_finrank_of_grClassesIndependent hO hM hG (fun t _ => hge t); omega⟩
  have hn0 : ¬ GrClassesIndependent M ω lam (Nat.find hex) := Nat.find_spec hex
  have h2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    push Not at hlt
    interval_cases h : Nat.find hex
    · exact hn0 (grClassesIndependent_zero M ω lam)
    · exact hn0 (grClassesIndependent_one h0)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    exact not_not.mp this
  · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hn0

theorem exists_homogeneous_relation {M : IntermediateField k Ω} {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ} {q : ℕ}
    (hq : GrClassesIndependent M ω lam q) (hq1 : ¬ GrClassesIndependent M ω lam (q + 1)) :
    ∃ g : ℕ → Ω, (∀ t < q, g t ≠ 0 → addValReal (g t) = lam q - lam t) ∧
      (lam q : EReal) < differentialVal M (ω q - ∑ t ∈ Finset.range q, g t • ω t) := by
  classical
  unfold GrClassesIndependent at hq1
  push Not at hq1
  obtain ⟨h, l, ⟨t1, ht1, hne1⟩, hl, hlt⟩ := hq1
  have hqne : h q ≠ 0 := by
    intro hq0
    have hsum : ∑ t ∈ Finset.range (q + 1), h t • ω t = ∑ t ∈ Finset.range q, h t • ω t := by
      rw [Finset.sum_range_succ, hq0, zero_smul, add_zero]
    rw [hsum] at hlt
    have ht1q : t1 < q := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht1 with h | h
      · exact h
      · exact absurd (h ▸ hq0) hne1
    exact absurd (hq h l ⟨t1, ht1q, hne1⟩ (fun t ht hne => hl t (by omega) hne)) (not_le.mpr hlt)
  have hlq := hl q (by omega) hqne
  rw [nu_eq_neg_log_norm hqne, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hlq
  refine ⟨fun t => -((h q)⁻¹ * h t), ?_, ?_⟩
  · intro t ht hne
    have hne' : h t ≠ 0 := by intro h0; apply hne; simp [h0]
    have hlt' := hl t (by omega) hne'
    rw [nu_eq_neg_log_norm hne', ← EReal.coe_add, EReal.coe_eq_coe_iff] at hlt'
    show addValReal (-((h q)⁻¹ * h t)) = _
    rw [addValReal_neg', addValReal_mul' (inv_ne_zero hqne) hne', addValReal_inv']
    simp only [addValReal] at hlq hlt' ⊢
    linarith
  · have heq : ω q - ∑ t ∈ Finset.range q, (-((h q)⁻¹ * h t)) • ω t =
        (h q)⁻¹ • ∑ t ∈ Finset.range (q + 1), h t • ω t := by
      rw [Finset.sum_range_succ, smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hqne,
        one_smul]
      simp only [neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add, smul_smul]
      abel
    rw [heq, differentialVal_smul M _ (inv_ne_zero hqne), nu_eq_neg_log_norm (inv_ne_zero hqne)]
    have e1 : l + (-Real.log ‖(h q)⁻¹‖) = lam q := by rw [norm_inv, Real.log_inv]; linarith
    have := ereal_coe_add_lt_add_of_lt_of_le (y := -Real.log ‖(h q)⁻¹‖) hlt (le_refl _)
    rw [e1, add_comm] at this; exact this

theorem exists_residue_constants_of_relation {F : MonomialFrame K} (hF : F.IsMonomialFrame) (hO : DifferentialFormFacts K F) {M : IntermediateField k Ω}
    (hM : IsThickTowerMember F M) {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ} (φ' : ℝ)
    (hlam : ∀ t, lam t = lam 0 + t * φ')
    (hge : ∀ t, (lam t : EReal) ≤ differentialVal M (ω t)) {q : ℕ} {g : ℕ → Ω}
    (hg : ∀ t < q, g t ≠ 0 → addValReal (g t) = lam q - lam t)
    (hrel : (lam q : EReal) < differentialVal M (ω q - ∑ t ∈ Finset.range q, g t • ω t)) :
    ∃ c : ℕ → Ω, (∀ t, c t ∈ residueCoordAlgClosure F) ∧
      (∀ t < q, c t ≠ 0 → ((q : ℝ) - t) * φ' ∈ divisibleValueGroup K) ∧
      (lam q : EReal) <
        differentialVal M (ω q - ∑ t ∈ Finset.range q, (c t * F.valuePow (((q : ℝ) - t) * φ')) • ω t) := by
  classical
  have hdiff : ∀ t, lam q - lam t = ((q : ℝ) - t) * φ' := fun t => by
    rw [hlam q, hlam t]; ring
  let c : ℕ → Ω := fun t =>
    if h : g t ≠ 0 then (hO.residueField_monomial_facts.2.2.2.2.1 (g t) h).exists.choose.1 else 0
  have hcκ : ∀ t, c t ∈ residueCoordAlgClosure F := by
    intro t
    by_cases h : g t ≠ 0
    · simp only [c, dif_pos h]; exact (hO.residueField_monomial_facts.2.2.2.2.1 (g t) h).exists.choose_spec.1
    · simp only [c, dif_neg h]; exact (residueCoordAlgClosure F).zero_mem
  have hΓ : ∀ t < q, g t ≠ 0 → ((q : ℝ) - t) * φ' ∈ divisibleValueGroup K := by
    intro t ht h
    rw [← hdiff t, ← hg t ht h]; exact hO.valueGroup_facts.1 (g t) h
  have hkey : ∀ t < q, ((lam q - lam t : ℝ) : EReal) <
      addVal (g t - c t * F.valuePow (((q : ℝ) - t) * φ')) := by
    intro t ht
    by_cases h : g t ≠ 0
    · obtain ⟨hκ, hne, hp2, heq⟩ := (hO.residueField_monomial_facts.2.2.2.2.1 (g t) h).exists.choose_spec
      set p := (hO.residueField_monomial_facts.2.2.2.2.1 (g t) h).exists.choose with hp
      have hc : c t = p.1 := by simp only [c, dif_pos h]; rfl
      have hγ : addValReal (g t) = ((q : ℝ) - t) * φ' := by rw [hg t ht h, hdiff t]
      have hγΓ := hΓ t ht h
      rw [hγ] at heq
      have e1 : g t - c t * F.valuePow (((q : ℝ) - t) * φ') =
          p.1 * F.valuePow (((q : ℝ) - t) * φ') * p.2 := by
        rw [hc]; nth_rewrite 1 [heq]; ring
      have hx : addVal (F.valuePow (((q : ℝ) - t) * φ')) = ((((q : ℝ) - t) * φ' : ℝ) : EReal) := by
        rw [nu_eq_neg_log_norm (hF.valuePow_ne_zero _ hγΓ)]
        have := hF.addValReal_valuePow _ hγΓ
        simp only [addValReal] at this ⊢
        rw [this]
      have h1 : addVal p.1 = 0 := by
        rw [nu_eq_neg_log_norm hne]; simp [addValReal, hO.residueField_monomial_facts.1 p.1 hκ hne]
      rw [e1, nu_mul', nu_mul', h1, hx, zero_add, hdiff t]
      have := ereal_coe_add_lt_add_of_lt_of_le (x := 0) (y := ((q : ℝ) - t) * φ') hp2 le_rfl
      rw [zero_add, add_comm] at this; exact this
    · push Not at h
      have hc : c t = 0 := by simp only [c, dif_neg (not_not.mpr h)]
      rw [h, hc, zero_mul, sub_zero, nu_zero_eq_top]; exact EReal.coe_lt_top _
  refine ⟨c, hcκ, fun t ht hc => hΓ t ht (fun h0 => hc (by simp only [c, h0]; simp)), ?_⟩
  have e2 : ω q - ∑ t ∈ Finset.range q, (c t * F.valuePow (((q : ℝ) - t) * φ')) • ω t =
      (ω q - ∑ t ∈ Finset.range q, g t • ω t) +
        ∑ t ∈ Finset.range q, (g t - c t * F.valuePow (((q : ℝ) - t) * φ')) • ω t := by
    simp only [sub_smul, Finset.sum_sub_distrib]; abel
  rw [e2]
  refine lt_differentialVal_add hrel (lt_differentialVal_sum _ _ fun t ht => ?_)
  rw [Finset.mem_range] at ht
  rw [(hO.differentialVal_seminorm M hM).1]
  have := ereal_coe_add_lt_add_of_lt_of_le (hkey t ht) (hge t)
  rwa [show lam q - lam t + lam t = lam q by ring] at this

theorem orth_and_differentialVal_eq_of_grClassesIndependent {F : MonomialFrame K} (hO : DifferentialFormFacts K F) {M : IntermediateField k Ω}
    (hM : IsThickTowerMember F M) {ω : ℕ → BoundedDifferentials M} {lam : ℕ → ℝ} {q : ℕ} (hG : GrClassesIndependent M ω lam q)
    (hge : ∀ t < q, (lam t : EReal) ≤ differentialVal M (ω t)) :
    IsValuationOrthogonal M (fun t : Fin q => ω t) ∧ ∀ t < q, differentialVal M (ω t) = lam t := by
  have hv : ∀ t < q, differentialVal M (ω t) = lam t := fun t ht => le_antisymm (differentialVal_le_of_grClassesIndependent hG ht) (hge t ht)
  have hne : ∀ i : Fin q, ω i ≠ 0 := by
    intro i h0
    have := hv i i.isLt
    rw [h0, differentialVal_zero] at this
    exact EReal.coe_ne_top _ this.symm
  exact ⟨(hO.orthogonal_of_independent_classes M hM q (fun i => ω i) hne (isGradedIndependent_of_grClassesIndependent hG hge)).1, hv⟩

end

end

end Foliation.Curves.Local.ThickTowers
