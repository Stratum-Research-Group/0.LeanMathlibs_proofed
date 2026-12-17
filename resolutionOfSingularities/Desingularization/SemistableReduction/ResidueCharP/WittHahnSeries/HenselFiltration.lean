import Mathlib

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

namespace SeriesFiltration

theorem eval_sub_mul_eval_mem_add_of_isUnit_derivative {B : Type u} [CommRing B] (I : ℝ → Ideal B) (hanti : ∀ g g', g ≤ g' → I g' ≤ I g)
    (hmul : ∀ g g' x y, x ∈ I g → y ∈ I g' → x * y ∈ I (g + g'))
    (f : Polynomial B) (b₀ w : B) (δ : ℝ) (hw : f.derivative.eval b₀ * w = 1)
    (c : B) (t : ℝ) (ht : δ ≤ t) (hc : c - b₀ ∈ I δ) (hF : f.eval c ∈ I t) :
    f.eval (c - w * f.eval c) ∈ I (t + δ) := by
  obtain ⟨k, hk⟩ := f.binomExpansion c (-(w * f.eval c))
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub c b₀ f.derivative
  have e1 : f.derivative.eval c = f.derivative.eval b₀ + (c - b₀) * q := by linear_combination hq
  have e2 : f.eval (c - w * f.eval c) =
      f.eval c * ((c - b₀) * (-(q * w))) + f.eval c * (f.eval c * (k * w ^ 2)) := by
    rw [sub_eq_add_neg, hk, e1]
    linear_combination (-(f.eval c)) * hw
  rw [e2]
  exact (I (t + δ)).add_mem (hmul t δ _ _ hF ((I δ).mul_mem_right _ hc))
    (hmul t δ _ _ hF ((I δ).mul_mem_right _ (hanti δ t ht hF)))

theorem exists_eval_eq_zero_of_complete_filtration {B : Type u} [CommRing B] (I : ℝ → Ideal B) (hanti : ∀ g g', g ≤ g' → I g' ≤ I g)
    (hmul : ∀ g g' x y, x ∈ I g → y ∈ I g' → x * y ∈ I (g + g'))
    (hsep : ∀ x, (∀ g, x ∈ I g) → x = 0)
    (hcomp : ∀ x : ℕ → B, (∀ g, ∃ N, ∀ m ≥ N, ∀ n ≥ N, x m - x n ∈ I g) → ∃ y, ∀ g, ∃ N, ∀ n ≥ N, y - x n ∈ I g)
    (f : Polynomial B) (b₀ w : B) (δ : ℝ) (hδ : 0 < δ) (hw : f.derivative.eval b₀ * w = 1) (h0 : f.eval b₀ ∈ I δ) :
    ∃ b, b - b₀ ∈ I δ ∧ f.eval b = 0 := by
  let b : ℕ → B := fun n => Nat.rec b₀ (fun _ c => c - w * f.eval c) n
  have hb0 : b 0 = b₀ := rfl
  have hbs : ∀ n, b (n + 1) = b n - w * f.eval (b n) := fun n => rfl
  have hle : ∀ n : ℕ, δ ≤ ((n : ℝ) + 1) * δ := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have inv : ∀ n : ℕ, b n - b₀ ∈ I δ ∧ f.eval (b n) ∈ I (((n : ℝ) + 1) * δ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [hb0, sub_self]; exact (I δ).zero_mem, ?_⟩
      rw [hb0]; simpa using h0
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · have : b (n + 1) - b₀ = (b n - b₀) - w * f.eval (b n) := by rw [hbs]; ring
        rw [this]
        exact (I δ).sub_mem ih.1 ((I δ).mul_mem_left _ (hanti _ _ (hle n) ih.2))
      · have h1 := eval_sub_mul_eval_mem_add_of_isUnit_derivative I hanti hmul f b₀ w δ hw (b n) _ (hle n) ih.1 ih.2
        rw [hbs]
        have : (((n + 1 : ℕ) : ℝ) + 1) * δ = ((n : ℝ) + 1) * δ + δ := by push_cast; ring
        rw [this]; exact h1
  have cau : ∀ n k : ℕ, b (n + k) - b n ∈ I (((n : ℝ) + 1) * δ) := by
    intro n k
    induction k with
    | zero => rw [Nat.add_zero, sub_self]; exact (I _).zero_mem
    | succ k ih =>
      have : b (n + (k + 1)) - b n = (b (n + k) - b n) - w * f.eval (b (n + k)) := by
        rw [← Nat.add_assoc, hbs]; ring
      rw [this]
      refine (I _).sub_mem ih ((I _).mul_mem_left _ (hanti _ _ ?_ (inv (n + k)).2))
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith
  have big : ∀ g : ℝ, ∃ N : ℕ, ∀ n ≥ N, g ≤ ((n : ℝ) + 1) * δ := by
    intro g
    obtain ⟨N, hN⟩ := exists_nat_gt (g / δ)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : g < N * δ := (div_lt_iff₀ hδ).1 hN
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨y, hy⟩ := hcomp b (by
    intro g
    obtain ⟨N, hN⟩ := big g
    have h1 : ∀ n ≥ N, b n - b N ∈ I g := fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact hanti _ _ (hN N le_rfl) (cau N k)
    refine ⟨N, fun m hm n hn => ?_⟩
    have : b m - b n = (b m - b N) - (b n - b N) := by ring
    rw [this]
    exact (I g).sub_mem (h1 m hm) (h1 n hn))
  refine ⟨y, ?_, hsep _ fun g => ?_⟩
  · obtain ⟨N, hN⟩ := hy δ
    have : y - b₀ = (y - b N) + (b N - b₀) := by ring
    rw [this]
    exact (I δ).add_mem (hN N le_rfl) (inv N).1
  · obtain ⟨N1, hN1⟩ := hy g
    obtain ⟨N2, hN2⟩ := big g
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub y (b (max N1 N2)) f
    have : f.eval y = (y - b (max N1 N2)) * q + f.eval (b (max N1 N2)) := by linear_combination hq
    rw [this]
    exact (I g).add_mem ((I g).mul_mem_right _ (hN1 _ (le_max_left _ _)))
      (hanti _ _ (hN2 _ (le_max_right _ _)) (inv _).2)

end SeriesFiltration

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
