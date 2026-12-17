import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
universe u

section
variable {σ : Type} {R : Type u} [CommRing R]

noncomputable def iterateFromZero (T : MvPowerSeries σ R → MvPowerSeries σ R) (N : ℕ) : MvPowerSeries σ R := T^[N] 0

theorem iterateFromZero_succ (T : MvPowerSeries σ R → MvPowerSeries σ R) (N : ℕ) : iterateFromZero T (N + 1) = T (iterateFromZero T N) := by
  simp [iterateFromZero, Function.iterate_succ_apply']

variable (T : MvPowerSeries σ R → MvPowerSeries σ R)
  (hT : ∀ F G (n : ℕ), (n : ℕ∞) ≤ (F - G).order → ((n + 1 : ℕ) : ℕ∞) ≤ (T F - T G).order)
include hT

theorem le_order_iterateFromZero_succ_sub (N : ℕ) : (N : ℕ∞) ≤ (iterateFromZero T (N + 1) - iterateFromZero T N).order := by
  induction N with
  | zero => simp
  | succ N ih =>
    have := hT _ _ N ih
    simpa [iterateFromZero_succ] using this

theorem le_order_iterateFromZero_sub (N : ℕ) : ∀ M, N ≤ M → (N : ℕ∞) ≤ (iterateFromZero T M - iterateFromZero T N).order := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hStartLe ih =>
    have h1 := le_order_iterateFromZero_succ_sub T hT M
    have h2 : (N : ℕ∞) ≤ (iterateFromZero T (M + 1) - iterateFromZero T M).order := le_trans (by exact_mod_cast hStartLe) h1
    have : iterateFromZero T (M + 1) - iterateFromZero T N = (iterateFromZero T (M + 1) - iterateFromZero T M) + (iterateFromZero T M - iterateFromZero T N) := by ring
    rw [this]
    exact le_trans (le_min h2 ih) (min_order_le_add)

theorem coeff_iterateFromZero_eq_of_degree_lt {d : σ →₀ ℕ} {N M : ℕ} (hN : d.degree < N) (hM : N ≤ M) :
    coeff d (iterateFromZero T M) = coeff d (iterateFromZero T N) := by
  have := le_order_iterateFromZero_sub T hT N M hM
  have h0 := coeff_of_lt_order (f := iterateFromZero T M - iterateFromZero T N) (d := d) (lt_of_lt_of_le (by exact_mod_cast hN) this)
  simpa [sub_eq_zero] using h0

noncomputable def limitOfIterates : MvPowerSeries σ R := fun d => coeff d (iterateFromZero T (d.degree + 1))

omit hT in
theorem coeff_limitOfIterates (d : σ →₀ ℕ) : coeff d (limitOfIterates T) = coeff d (iterateFromZero T (d.degree + 1)) := rfl

theorem le_order_limitOfIterates_sub (N : ℕ) : (N : ℕ∞) ≤ (limitOfIterates T - iterateFromZero T N).order := by
  refine nat_le_order (fun d hd => ?_)
  rw [map_sub, coeff_limitOfIterates, coeff_iterateFromZero_eq_of_degree_lt T hT (Nat.lt_succ_self _) (show d.degree + 1 ≤ N by omega), sub_self]

theorem apply_limitOfIterates : T (limitOfIterates T) = limitOfIterates T := by
  have key : ∀ N : ℕ, (N : ℕ∞) ≤ (T (limitOfIterates T) - limitOfIterates T).order := by
    intro N
    have h1 := hT _ _ N (le_order_limitOfIterates_sub T hT N)
    rw [← iterateFromZero_succ T] at h1
    have h2 := le_order_limitOfIterates_sub T hT (N + 1)
    have : T (limitOfIterates T) - limitOfIterates T = (T (limitOfIterates T) - iterateFromZero T (N + 1)) - (limitOfIterates T - iterateFromZero T (N + 1)) := by ring
    rw [this]
    refine le_trans ?_ (le_trans (le_min h1 (by rwa [order_neg])) min_order_le_add |>.trans (le_of_eq ?_))
    · exact_mod_cast Nat.le_succ N
    · rw [sub_eq_add_neg (T (limitOfIterates T) - iterateFromZero T (N + 1))]
  have : (T (limitOfIterates T) - limitOfIterates T).order = ⊤ := by
    refine le_antisymm le_top ?_
    exact ENat.forall_natCast_le_iff_le.mp (fun a _ => key a)
  rw [order_eq_top_iff] at this
  exact sub_eq_zero.mp this

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
