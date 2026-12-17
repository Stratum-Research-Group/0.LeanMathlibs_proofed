import Desingularization.SemistableReduction.TaylorPolydiscs.SeparableRootSeparation
open scoped Topology
open Filter Polynomial

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)

def Ultralimit.ofContractingFamily {F : Type*} [NormedRing F] (f : ∀ a, F →+* H a) (hf : ∀ a x, ‖f a x‖ ≤ ‖x‖) : F →+* D.R :=
  (RingHom.pi f).codRestrict D.R fun x => (D.mem _).2 ⟨‖x‖, fun a => hf a x⟩

@[simp] lemma Ultralimit.ofContractingFamily_apply {F : Type*} [NormedRing F] (f : ∀ a, F →+* H a) (hf : ∀ a x, ‖f a x‖ ≤ ‖x‖)
    (x : F) (a : ι) : ((D.ofContractingFamily f hf x : D.R) : ∀ a, H a) a = f a x := rfl

lemma Ultralimit.norm_toLimit_ofContractingFamily {F : Type*} [NormedRing F] (f : ∀ a, F →+* H a) (hf : ∀ a x, ‖f a x‖ = ‖x‖) (x : F) :
    ‖D.φ (D.ofContractingFamily f (fun a x => (hf a x).le) x)‖ = ‖x‖ := D.norm_toLimit_of_norm_const fun a => hf a x

def Ultralimit.boundedFamiliesIn (Om : ∀ a, Subfield (H a)) : Subring D.R where
  carrier := {y | ∀ a, (y : ∀ a, H a) a ∈ Om a}
  mul_mem' := fun hx hy a => (Om a).mul_mem (hx a) (hy a)
  one_mem' := fun a => (Om a).one_mem
  add_mem' := fun hx hy a => (Om a).add_mem (hx a) (hy a)
  zero_mem' := fun a => (Om a).zero_mem
  neg_mem' := fun hx a => (Om a).neg_mem (hx a)

def Ultralimit.limitSubfield (Om : ∀ a, Subfield (H a)) : Subfield D.S :=
  { (D.boundedFamiliesIn Om).map D.φ with
    inv_mem' := by
      classical
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Subring.mem_map.1 hy
      by_cases h0 : D.φ w = 0
      · rw [h0, inv_zero]; exact ((D.boundedFamiliesIn Om).map D.φ).zero_mem
      set c := ‖D.φ w‖
      have hc : 0 < c := norm_pos_iff.2 h0
      let w' : ∀ a, H a := fun a => if c / 2 < ‖(w : ∀ a, H a) a‖ then ((w : ∀ a, H a) a)⁻¹ else 0
      have hb : ∃ C : ℝ, ∀ a, ‖w' a‖ ≤ C := ⟨2 / c, fun a => by
        simp only [w']
        split_ifs with h
        · rw [norm_inv]
          have : 0 < ‖(w : ∀ a, H a) a‖ := lt_trans (half_pos hc) h
          rw [inv_le_iff_one_le_mul₀ this]
          rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)] at h
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
        · simp; positivity⟩
      have hm : D.mkBounded w' hb ∈ D.boundedFamiliesIn Om := fun a => by
        simp only [Ultralimit.coe_mkBounded, w']
        split_ifs
        · exact (Om a).inv_mem (hw a)
        · exact (Om a).zero_mem
      have hinv : D.φ (D.mkBounded w' hb) = (D.φ w)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, ← map_one D.φ]
        refine D.toLimit_eq_of_eventuallyEq ((D.eventually_lt_norm_of_lt_norm_toLimit (half_lt_self hc)).mono fun a ha => ?_)
        have ha' : c / 2 < ‖(w : ∀ a, H a) a‖ := ha
        have : (w : ∀ a, H a) a ≠ 0 := fun h => by simp [h] at ha; linarith
        simp [w', ha', this]
      rw [← hinv]
      exact Subring.mem_map.2 ⟨_, hm, rfl⟩ }

lemma Ultralimit.mem_limitSubfield {Om : ∀ a, Subfield (H a)} {y : D.S} : y ∈ D.limitSubfield Om ↔ ∃ w ∈ D.boundedFamiliesIn Om, D.φ w = y :=
  Subring.mem_map

lemma norm_root_le_max_one_sum_norm_coeff {E : Type*} [NormedField E] {n : ℕ} (hn : 0 < n) (c : Fin n → E) (r : E)
    (h : r ^ n + ∑ i : Fin n, c i * r ^ (i : ℕ) = 0) : ‖r‖ ≤ max 1 (∑ i, ‖c i‖) := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖r‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : ∑ i, ‖c i‖ < ‖r‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  have heq : r ^ n = -∑ i : Fin n, c i * r ^ (i : ℕ) := eq_neg_of_add_eq_zero_left h
  have hle : ‖r‖ ^ n ≤ (∑ i, ‖c i‖) * ‖r‖ ^ (n - 1) := by
    rw [← norm_pow, heq, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by omega)) (norm_nonneg _)
  have : (∑ i, ‖c i‖) * ‖r‖ ^ (n - 1) < ‖r‖ * ‖r‖ ^ (n - 1) :=
    mul_lt_mul_of_pos_right h2 (pow_pos (by linarith) _)
  rw [← pow_succ', Nat.sub_add_cancel hn] at this
  linarith

theorem Ultralimit.isAlgClosed_limitSubfield (Om : ∀ a, Subfield (H a)) (hac : ∀ a, IsAlgClosed (Om a)) : IsAlgClosed (D.limitSubfield Om) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun q hq hirr => ?_
  set n := q.natDegree with hn
  have hn0 : 0 < n := hq.natDegree_pos_of_not_isUnit hirr.not_isUnit
  have hco : ∀ i : Fin n, ∃ w ∈ D.boundedFamiliesIn Om, D.φ w = (q.coeff i : D.S) := fun i => D.mem_limitSubfield.1 (q.coeff i).2
  choose w hw hφw using hco
  have hbd : ∀ i, ∃ C : ℝ, ∀ a, ‖(w i : ∀ a, H a) a‖ ≤ C := fun i => (D.mem _).1 (w i).2
  choose Cw hCw using hbd
  have hroot : ∀ a, ∃ r : Om a, ((X ^ n + ∑ i : Fin n, Polynomial.C (⟨(w i : ∀ a, H a) a, hw i a⟩ : Om a) *
      X ^ (i : ℕ)) : (Om a)[X]).eval r = 0 := fun a => by
    have := hac a
    refine IsAlgClosed.exists_root _ ?_
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast hn0.ne'
    · rw [degree_X_pow]; exact degree_sum_fin_lt _
  choose r hr using hroot
  have hr' : ∀ a, ((r a : H a)) ^ n + ∑ i : Fin n, (w i : ∀ a, H a) a * (r a : H a) ^ (i : ℕ) = 0 := fun a => by
    have := congrArg (fun t : Om a => (t : H a)) (hr a)
    simpa [eval_finsetSum] using this
  have hrb : ∃ C : ℝ, ∀ a, ‖(fun a => (r a : H a)) a‖ ≤ C := ⟨max 1 (∑ i, Cw i), fun a =>
    (norm_root_le_max_one_sum_norm_coeff hn0 _ _ (hr' a)).trans (max_le_max le_rfl (Finset.sum_le_sum fun i _ => hCw i a))⟩
  set ρ := D.mkBounded (fun a => (r a : H a)) hrb
  have hρ : ρ ∈ D.boundedFamiliesIn Om := fun a => (r a).2
  refine ⟨⟨D.φ ρ, D.mem_limitSubfield.2 ⟨ρ, hρ, rfl⟩⟩, ?_⟩
  apply Subtype.val_injective
  have hz : ρ ^ n + ∑ i : Fin n, w i * ρ ^ (i : ℕ) = 0 := by
    apply Subtype.ext; funext a
    simpa [Finset.sum_apply, ρ] using hr' a
  have := congrArg D.φ hz
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, hφw] at this
  conv_lhs => rw [hq.as_sum]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  push_cast
  rw [Finset.sum_range (fun i => (q.coeff i : D.S) * D.φ ρ ^ i)]
  simpa using this

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
