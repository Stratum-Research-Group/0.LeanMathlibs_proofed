import Foliation.Curves.Local.Derivations.LocalDerivationStatements

open scoped NNReal Topology
open Polynomial Filter

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

lemma nu_of_ne {a : Ω} (ha : a ≠ 0) : addVal a = ((addValReal a : ℝ) : EReal) := by
  unfold addVal addValReal; simp [ha]

lemma nu_zero' : addVal (0 : Ω) = ⊤ := by unfold addVal; simp

lemma nu_eq_top_iff' (a : Ω) : addVal a = ⊤ ↔ a = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [nu_zero']
  · rw [nu_of_ne ha]; simp [ha]

lemma nu_ne_bot' (a : Ω) : addVal a ≠ ⊥ := by
  by_cases ha : a = 0
  · subst ha; simp [nu_zero']
  · rw [nu_of_ne ha]; exact EReal.coe_ne_bot _

lemma nu_mul' (a b : Ω) : addVal (a * b) = addVal a + addVal b := by
  by_cases ha : a = 0
  · subst ha; rw [zero_mul, nu_zero', EReal.top_add_of_ne_bot (nu_ne_bot' b)]
  by_cases hb : b = 0
  · subst hb; rw [mul_zero, nu_zero', EReal.add_top_of_ne_bot (nu_ne_bot' a)]
  rw [nu_of_ne (mul_ne_zero ha hb), nu_of_ne ha, nu_of_ne hb, ← EReal.coe_add]
  congr 1
  unfold addValReal
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  ring

lemma coe_le_nu_iff' (a : Ω) (c : ℝ) : ((c : ℝ) : EReal) ≤ addVal a ↔ ‖a‖ ≤ Real.exp (-c) := by
  by_cases ha : a = 0
  · subst ha; simp [nu_zero', (Real.exp_pos _).le]
  rw [nu_of_ne ha, EReal.coe_le_coe_iff]
  unfold addValReal
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [← Real.log_le_iff_le_exp hp]
  constructor <;> intro h <;> linarith

lemma coe_lt_nu_iff' (a : Ω) (c : ℝ) : ((c : ℝ) : EReal) < addVal a ↔ ‖a‖ < Real.exp (-c) := by
  by_cases ha : a = 0
  · subst ha; simp [nu_zero', Real.exp_pos]
  rw [nu_of_ne ha, EReal.coe_lt_coe_iff]
  unfold addValReal
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [← Real.log_lt_iff_lt_exp hp]
  constructor <;> intro h <;> linarith

lemma nu_neg' (a : Ω) : addVal (-a) = addVal a := by
  by_cases ha : a = 0
  · subst ha; simp
  rw [nu_of_ne (neg_ne_zero.mpr ha), nu_of_ne ha]; unfold addValReal; rw [norm_neg]

lemma nu_inv' {a : Ω} (ha : a ≠ 0) : addVal a⁻¹ = - addVal a := by
  rw [nu_of_ne (inv_ne_zero ha), nu_of_ne ha, ← EReal.coe_neg]
  unfold addValReal; rw [norm_inv, Real.log_inv]

lemma min_le_nu_add' [IsUltrametricDist Ω] (a b : Ω) : min (addVal a) (addVal b) ≤ addVal (a + b) := by
  by_cases hab : a + b = 0
  · rw [hab, nu_zero']; exact le_top
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [nu_of_ne ha, nu_of_ne hb, nu_of_ne hab]
  have h1 := IsUltrametricDist.norm_add_le_max a b
  have hp : 0 < ‖a + b‖ := norm_pos_iff.mpr hab
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h] at h1
    have := Real.log_le_log hp h1
    refine min_le_of_right_le (EReal.coe_le_coe_iff.mpr ?_)
    unfold addValReal; linarith
  · rw [max_eq_left h] at h1
    have := Real.log_le_log hp h1
    refine min_le_of_left_le (EReal.coe_le_coe_iff.mpr ?_)
    unfold addValReal; linarith

lemma le_br_iff' (L : IntermediateField k Ω) (h : Ω) (c : EReal) :
    c ≤ breadth L h ↔ ∀ c' < c, ∃ a ∈ L, c' < addVal (h - a) := by
  unfold breadth
  constructor
  · intro hc c' hc'
    obtain ⟨a, ha⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hc' hc)
    exact ⟨a, a.2, ha⟩
  · intro H
    refine le_of_forall_lt fun c' hc' => ?_
    obtain ⟨a, haL, ha⟩ := H c' hc'
    exact lt_of_lt_of_le ha (le_iSup (fun b : L => addVal (h - (b : Ω))) ⟨a, haL⟩)

lemma le_derivationOrderOn_iff' (L : IntermediateField k Ω) (θ : L → Ω) (c : EReal) :
    c ≤ derivationOrderOn L θ ↔ ∀ h : L, h ≠ 0 → c + addVal (h : Ω) ≤ addVal (θ h) := by
  unfold derivationOrderOn
  simp only [le_iInf_iff]
  refine forall_congr' fun h => forall_congr' fun hh => ?_
  have hh' : (h : Ω) ≠ 0 := by simpa using hh
  rw [nu_of_ne hh']
  exact EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

theorem addValBasicProperties : AddValBasicProperties (k := k) (Ω := Ω) := by
  intro hU
  exact ⟨nu_eq_top_iff', nu_ne_bot', fun a ha => nu_of_ne ha, nu_mul', fun a b => min_le_nu_add' a b,
    nu_neg', fun a ha => nu_inv' ha, coe_le_nu_iff', coe_lt_nu_iff', le_br_iff', le_derivationOrderOn_iff'⟩

end Foliation.Curves.Local.Derivations
