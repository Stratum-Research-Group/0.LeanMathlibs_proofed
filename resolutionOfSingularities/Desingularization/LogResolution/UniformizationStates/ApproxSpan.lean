import Desingularization.LogResolution.UniformizationStates.UnitFractionField
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (E : Subfield M) (θ : M)

theorem comp_mem_lifts_subtype (A : Subring M) {f h : M[X]} (hf : f ∈ lifts A.subtype) (hh : h ∈ lifts A.subtype) :
    f.comp h ∈ lifts A.subtype := by
  obtain ⟨f₀, hf₀⟩ := (mem_lifts _).1 hf
  obtain ⟨h₀, hh₀⟩ := (mem_lifts _).1 hh
  exact (mem_lifts _).2 ⟨f₀.comp h₀, by rw [map_comp, hf₀, hh₀]⟩

def adjoinRootSubfield {g : M[X]} (hg : g.Monic) (hgE : ∀ i, g.coeff i ∈ E) (hgθ : g.eval θ = 0) :
    Subfield M where
  carrier := {x | ∃ f ∈ lifts E.toSubring.subtype, x = f.eval θ}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨h, hh, rfl⟩; exact ⟨f + h, add_mem hf hh, by rw [eval_add]⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨h, hh, rfl⟩; exact ⟨f * h, mul_mem hf hh, by rw [eval_mul]⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨-f, (mem_lifts_subtype_iff _).2 fun i => ?_, by rw [eval_neg]⟩
    rw [coeff_neg]; exact E.toSubring.neg_mem ((mem_lifts_subtype_iff _).1 hf i)
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases hx : f.eval θ = 0
    · exact ⟨0, zero_mem _, by rw [hx, inv_zero, eval_zero]⟩
    obtain ⟨n, c, hc, hrel⟩ := exists_monic_relation_eval_of_monic_root E.toSubring hg hgE hgθ ((mem_lifts_subtype_iff _).1 hf)
    obtain ⟨U, hU, hUx⟩ := exists_inv_eq_eval_of_monic_relation E hx ⟨n, c, hc, hrel⟩
    exact ⟨U.comp f, comp_mem_lifts_subtype _ ((mem_lifts_subtype_iff E.toSubring).2 hU) hf, by rw [eval_comp, hUx]⟩

def approxSpanSet (r : ℕ) : Set M :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ b : Fin r → M, (∀ i, b i ∈ E) ∧ ‖x - ∑ j, b j * θ ^ (j : ℕ)‖ < ε}

variable {E θ} {r : ℕ}

theorem zero_mem_approxSpanSet : (0 : M) ∈ approxSpanSet E θ r := fun ε hε =>
  ⟨0, fun _ => E.zero_mem, by simpa using hε⟩

theorem add_mem_approxSpanSet {x y : M} (hx : x ∈ approxSpanSet E θ r) (hy : y ∈ approxSpanSet E θ r) : x + y ∈ approxSpanSet E θ r := by
  intro ε hε
  obtain ⟨b, hb, h1⟩ := hx ε hε
  obtain ⟨b', hb', h2⟩ := hy ε hε
  refine ⟨b + b', fun i => E.add_mem (hb i) (hb' i), ?_⟩
  have e : x + y - ∑ j, (b + b') j * θ ^ (j : ℕ) =
      (x - ∑ j, b j * θ ^ (j : ℕ)) + (y - ∑ j, b' j * θ ^ (j : ℕ)) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  rw [e]; exact (norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem mul_mem_approxSpanSet_of_mem_subfield {a x : M} (ha : a ∈ E) (hx : x ∈ approxSpanSet E θ r) : a * x ∈ approxSpanSet E θ r := by
  intro ε hε
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]; exact zero_mem_approxSpanSet ε hε
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  obtain ⟨b, hb, h1⟩ := hx (ε / ‖a‖) (div_pos hε hpos)
  refine ⟨fun j => a * b j, fun i => E.mul_mem ha (hb i), ?_⟩
  have e : a * x - ∑ j, a * b j * θ ^ (j : ℕ) = a * (x - ∑ j, b j * θ ^ (j : ℕ)) := by
    rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
  rw [e, norm_mul]
  rwa [lt_div_iff₀ hpos, mul_comm] at h1

theorem sum_mem_approxSpanSet {ι : Type*} (t : Finset ι) (f : ι → M) (hf : ∀ i ∈ t, f i ∈ approxSpanSet E θ r) :
    ∑ i ∈ t, f i ∈ approxSpanSet E θ r :=
  Finset.sum_induction f (· ∈ approxSpanSet E θ r) (fun _ _ => add_mem_approxSpanSet) zero_mem_approxSpanSet hf

theorem mem_approxSpanSet_of_forall_dist_lt {x : M} (h : ∀ ε : ℝ, 0 < ε → ∃ y ∈ approxSpanSet E θ r, ‖x - y‖ < ε) :
    x ∈ approxSpanSet E θ r := by
  intro ε hε
  obtain ⟨y, hy, h1⟩ := h ε hε
  obtain ⟨b, hb, h2⟩ := hy ε hε
  refine ⟨b, hb, ?_⟩
  have e : x - ∑ j, b j * θ ^ (j : ℕ) = (x - y) + (y - ∑ j, b j * θ ^ (j : ℕ)) := by ring
  rw [e]; exact (norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem pow_mem_approxSpanSet_of_lt {i : ℕ} (hi : i < r) : θ ^ i ∈ approxSpanSet E θ r := by
  intro ε hε
  refine ⟨fun j => if (j : ℕ) = i then 1 else 0, fun j => by
    show (if (j : ℕ) = i then (1 : M) else 0) ∈ E
    split_ifs
    · exact E.one_mem
    · exact E.zero_mem, ?_⟩
  have : ∑ j : Fin r, (if (j : ℕ) = i then (1 : M) else 0) * θ ^ (j : ℕ) = θ ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (if j = i then (1 : M) else 0) * θ ^ j) r]
    simp [ite_mul, Finset.sum_ite_eq', Finset.mem_range.2 hi]
  rw [this, sub_self, norm_zero]; exact hε

variable (hθ : ‖θ‖ ≤ 1) (hr : 0 < r)
  (happ : ∀ ε : ℝ, 0 < ε → ∃ b : Fin r → M, (∀ i, b i ∈ E) ∧ ‖θ ^ r - ∑ j, b j * θ ^ (j : ℕ)‖ < ε)

include happ in
theorem pow_mem_approxSpanSet_of_le {i : ℕ} (hi : i ≤ r) : θ ^ i ∈ approxSpanSet E θ r := by
  rcases hi.lt_or_eq with h | rfl
  · exact pow_mem_approxSpanSet_of_lt h
  · exact happ

include hθ happ in
theorem base_mul_mem_approxSpanSet {x : M} (hx : x ∈ approxSpanSet E θ r) : θ * x ∈ approxSpanSet E θ r := by
  refine mem_approxSpanSet_of_forall_dist_lt fun ε hε => ?_
  obtain ⟨b, hb, h1⟩ := hx ε hε
  refine ⟨∑ j, b j * θ ^ ((j : ℕ) + 1), sum_mem_approxSpanSet _ _ fun j _ =>
    mul_mem_approxSpanSet_of_mem_subfield (hb j) (pow_mem_approxSpanSet_of_le happ (Nat.succ_le_of_lt j.2)), ?_⟩
  have e : θ * x - ∑ j, b j * θ ^ ((j : ℕ) + 1) = θ * (x - ∑ j, b j * θ ^ (j : ℕ)) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ).trans_lt h1

include hθ hr happ in
theorem pow_mem_approxSpanSet (n : ℕ) : θ ^ n ∈ approxSpanSet E θ r := by
  induction n with
  | zero => exact pow_mem_approxSpanSet_of_lt hr
  | succ n ih => rw [pow_succ']; exact base_mul_mem_approxSpanSet hθ happ ih

include hθ hr happ in
theorem eval_mem_approxSpanSet {f : M[X]} (hf : ∀ i, f.coeff i ∈ E) : f.eval θ ∈ approxSpanSet E θ r := by
  rw [eval_eq_sum_range]
  exact sum_mem_approxSpanSet _ _ fun i _ => mul_mem_approxSpanSet_of_mem_subfield (hf i) (pow_mem_approxSpanSet hθ hr happ i)

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields
