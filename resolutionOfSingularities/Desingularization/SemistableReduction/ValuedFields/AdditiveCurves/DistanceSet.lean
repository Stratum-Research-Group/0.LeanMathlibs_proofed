import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CommonDenominator
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace AdmissibleBasis

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (E : Subfield M) (θ : M)

theorem comp_mem_lifts (A : Subring M) {f h : M[X]} (hf : f ∈ lifts A.subtype) (hh : h ∈ lifts A.subtype) :
    f.comp h ∈ lifts A.subtype := by
  obtain ⟨f₀, hf₀⟩ := (mem_lifts _).1 hf
  obtain ⟨h₀, hh₀⟩ := (mem_lifts _).1 hh
  exact (mem_lifts _).2 ⟨f₀.comp h₀, by rw [map_comp, hf₀, hh₀]⟩

def polynomialField {g : M[X]} (hg : g.Monic) (hgE : ∀ i, g.coeff i ∈ E) (hgθ : g.eval θ = 0) :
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
    refine ⟨-f, (mem_lifts_iff _).2 fun i => ?_, by rw [eval_neg]⟩
    rw [coeff_neg]; exact E.toSubring.neg_mem ((mem_lifts_iff _).1 hf i)
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases hx : f.eval θ = 0
    · exact ⟨0, zero_mem _, by rw [hx, inv_zero, eval_zero]⟩
    obtain ⟨n, c, hc, hrel⟩ := exists_integral_relation E.toSubring hg hgE hgθ ((mem_lifts_iff _).1 hf)
    obtain ⟨U, hU, hUx⟩ := exists_exact_inv E hx ⟨n, c, hc, hrel⟩
    exact ⟨U.comp f, comp_mem_lifts _ ((mem_lifts_iff E.toSubring).2 hU) hf, by rw [eval_comp, hUx]⟩

def BasisSet (r : ℕ) : Set M :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ b : Fin r → M, (∀ i, b i ∈ E) ∧ ‖x - ∑ j, b j * θ ^ (j : ℕ)‖ < ε}

variable {E θ} {r : ℕ}

theorem distanceSet_zero : (0 : M) ∈ BasisSet E θ r := fun ε hε =>
  ⟨0, fun _ => E.zero_mem, by simpa using hε⟩

theorem distanceSet_add {x y : M} (hx : x ∈ BasisSet E θ r) (hy : y ∈ BasisSet E θ r) : x + y ∈ BasisSet E θ r := by
  intro ε hε
  obtain ⟨b, hb, h1⟩ := hx ε hε
  obtain ⟨b', hb', h2⟩ := hy ε hε
  refine ⟨b + b', fun i => E.add_mem (hb i) (hb' i), ?_⟩
  have e : x + y - ∑ j, (b + b') j * θ ^ (j : ℕ) =
      (x - ∑ j, b j * θ ^ (j : ℕ)) + (y - ∑ j, b' j * θ ^ (j : ℕ)) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  rw [e]; exact (norm_add_le _ _).trans_lt (max_lt h1 h2)

theorem distanceSet_smul {a x : M} (ha : a ∈ E) (hx : x ∈ BasisSet E θ r) : a * x ∈ BasisSet E θ r := by
  intro ε hε
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]; exact distanceSet_zero ε hε
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  obtain ⟨b, hb, h1⟩ := hx (ε / ‖a‖) (div_pos hε hpos)
  refine ⟨fun j => a * b j, fun i => E.mul_mem ha (hb i), ?_⟩
  have e : a * x - ∑ j, a * b j * θ ^ (j : ℕ) = a * (x - ∑ j, b j * θ ^ (j : ℕ)) := by
    rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
  rw [e, norm_mul]
  rwa [lt_div_iff₀ hpos, mul_comm] at h1

theorem distanceSet_sum {ι : Type*} (t : Finset ι) (f : ι → M) (hf : ∀ i ∈ t, f i ∈ BasisSet E θ r) :
    ∑ i ∈ t, f i ∈ BasisSet E θ r :=
  Finset.sum_induction f (· ∈ BasisSet E θ r) (fun _ _ => distanceSet_add) distanceSet_zero hf

theorem distanceSet_of_approx {x : M} (h : ∀ ε : ℝ, 0 < ε → ∃ y ∈ BasisSet E θ r, ‖x - y‖ < ε) :
    x ∈ BasisSet E θ r := by
  intro ε hε
  obtain ⟨y, hy, h1⟩ := h ε hε
  obtain ⟨b, hb, h2⟩ := hy ε hε
  refine ⟨b, hb, ?_⟩
  have e : x - ∑ j, b j * θ ^ (j : ℕ) = (x - y) + (y - ∑ j, b j * θ ^ (j : ℕ)) := by ring
  rw [e]; exact (norm_add_le _ _).trans_lt (max_lt h1 h2)

theorem distanceSet_pow_lt {i : ℕ} (hi : i < r) : θ ^ i ∈ BasisSet E θ r := by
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
theorem distanceSet_pow_le {i : ℕ} (hi : i ≤ r) : θ ^ i ∈ BasisSet E θ r := by
  rcases hi.lt_or_eq with h | rfl
  · exact distanceSet_pow_lt h
  · exact happ

include hθ happ in
theorem distanceSet_mul_theta {x : M} (hx : x ∈ BasisSet E θ r) : θ * x ∈ BasisSet E θ r := by
  refine distanceSet_of_approx fun ε hε => ?_
  obtain ⟨b, hb, h1⟩ := hx ε hε
  refine ⟨∑ j, b j * θ ^ ((j : ℕ) + 1), distanceSet_sum _ _ fun j _ =>
    distanceSet_smul (hb j) (distanceSet_pow_le happ (Nat.succ_le_of_lt j.2)), ?_⟩
  have e : θ * x - ∑ j, b j * θ ^ ((j : ℕ) + 1) = θ * (x - ∑ j, b j * θ ^ (j : ℕ)) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ).trans_lt h1

include hθ hr happ in
theorem distanceSet_pow (n : ℕ) : θ ^ n ∈ BasisSet E θ r := by
  induction n with
  | zero => exact distanceSet_pow_lt hr
  | succ n ih => rw [pow_succ']; exact distanceSet_mul_theta hθ happ ih

include hθ hr happ in
theorem distanceSet_poly {f : M[X]} (hf : ∀ i, f.coeff i ∈ E) : f.eval θ ∈ BasisSet E θ r := by
  rw [eval_eq_sum_range]
  exact distanceSet_sum _ _ fun i _ => distanceSet_smul (hf i) (distanceSet_pow hθ hr happ i)

end AdmissibleBasis
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
