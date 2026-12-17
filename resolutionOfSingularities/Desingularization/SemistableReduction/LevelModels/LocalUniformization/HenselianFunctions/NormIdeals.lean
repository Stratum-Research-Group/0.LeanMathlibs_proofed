import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TruncatedGenericPointJacobian
open MvPolynomial Filter Topology
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace TateHensel

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_add_sub_le_pow_of_norm_succ_sub_le (a : ℕ → F) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ∀ n, ‖a (n + 1) - a n‖ ≤ θ ^ (n + 1))
    (n k : ℕ) : ‖a (n + k) - a n‖ ≤ θ ^ (n + 1) := by
  induction k with
  | zero => simp [pow_nonneg hθ0]
  | succ k ih =>
    have e : a (n + (k + 1)) - a n = (a (n + k + 1) - a (n + k)) + (a (n + k) - a n) := by
      rw [← add_assoc]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h _).trans ?_) ih)
    exact pow_le_pow_of_le_one hθ0 hθ1 (by omega)

theorem exists_tendsto_and_norm_sub_le_pow [CompleteSpace F] (a : ℕ → F) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∀ n, ‖a (n + 1) - a n‖ ≤ θ ^ (n + 1)) :
    ∃ L, Tendsto a atTop (𝓝 L) ∧ ∀ n, ‖L - a n‖ ≤ θ ^ (n + 1) := by
  have hc : CauchySeq a := by
    refine cauchySeq_of_le_geometric θ θ hθ1 (fun n => ?_)
    rw [dist_eq_norm, norm_sub_rev, ← pow_succ']
    exact h n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun n => ?_⟩
  have h1 : Tendsto (fun k => a (n + k)) atTop (𝓝 L) := by
    have := hL.comp (tendsto_add_atTop_nat n)
    refine this.congr (fun k => ?_)
    simp [add_comm]
  exact le_of_tendsto ((h1.sub_const (a n)).norm)
    (Eventually.of_forall fun k => norm_add_sub_le_pow_of_norm_succ_sub_le a θ hθ0 hθ1.le h n k)

section
variable {R : Type*} [CommRing R] (χ : R →+* F) (hχ : ∀ r, ‖χ r‖ ≤ 1)

def normLeIdeal (t : ℝ) (ht : 0 ≤ t) : Ideal R where
  carrier := {r | ‖χ r‖ ≤ t}
  add_mem' := fun {x y} hx hy => by
    show ‖χ (x + y)‖ ≤ t
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by show ‖χ 0‖ ≤ t; simpa using ht
  smul_mem' := fun c {x} hx => by
    show ‖χ (c * x)‖ ≤ t
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ c)).trans hx

theorem mem_normLeIdeal {t : ℝ} {ht : 0 ≤ t} {r : R} : r ∈ normLeIdeal χ hχ t ht ↔ ‖χ r‖ ≤ t := Iff.rfl

theorem normLeIdeal_pow_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    normLeIdeal χ hχ t ht ^ n ≤ normLeIdeal χ hχ (t ^ n) (pow_nonneg ht n) := by
  induction n with
  | zero =>
    intro r _
    rw [mem_normLeIdeal, pow_zero]; exact hχ r
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 (fun r hr s hs => ?_)
    rw [mem_normLeIdeal, map_mul, norm_mul, pow_succ]
    exact mul_le_mul (ih hr) hs (norm_nonneg _) (pow_nonneg ht n)

def normLtOneIdeal : Ideal R where
  carrier := {r | ‖χ r‖ < 1}
  add_mem' := fun {x y} hx hy => by
    show ‖χ (x + y)‖ < 1
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := by show ‖χ 0‖ < 1; simp
  smul_mem' := fun c {x} hx => by
    show ‖χ (c * x)‖ < 1
    rw [map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hχ c)) hx

theorem mem_normLtOneIdeal {r : R} : r ∈ normLtOneIdeal χ hχ ↔ ‖χ r‖ < 1 := Iff.rfl
end

theorem norm_eval₂_le_one {A : Type*} {σ : Type*} [CommRing A] (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (w : σ → F)
    (hw : ∀ i, ‖w i‖ ≤ 1) (q : MvPolynomial σ A) : ‖eval₂ π w q‖ ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hπ a
  | add p q hp hq =>
    rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p k hp =>
    rw [eval₂_mul, eval₂_X, norm_mul]; exact mul_le_one₀ hp (norm_nonneg _) (hw k)

end TateHensel
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
