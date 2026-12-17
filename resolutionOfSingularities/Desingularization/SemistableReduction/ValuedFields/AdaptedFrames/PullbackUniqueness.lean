import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedPowerSeries
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

section
variable {E : Type u} [NormedField E] {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]
  {S : Type} [Fintype S] [DecidableEq S] {Q : Type u} [CommRing Q] [CharP Q p]

lemma order_pow_mul {d : ℕ} {f : MvPowerSeries S Q} (hf : order d f) : ∀ k : ℕ, order (d * k) (f ^ k)
  | 0 => by simpa using order_zero_of_constantCoeff_ne_zero (1 : MvPowerSeries S Q)
  | k + 1 => by
    rw [pow_succ, Nat.mul_succ]
    exact (order_pow_mul hf k).mul hf

theorem ringHom_eq_of_pullback (u : ι → E) (hu : IsOrthogonalBasis p u) (φ₁ φ₂ : E →+* MvPowerSeries S Q)
    (hc : ∀ x, constantCoeff (φ₁ x) = constantCoeff (φ₂ x)) (hu' : ∀ i, φ₁ (u i) = φ₂ (u i)) :
    φ₁ = φ₂ := by
  have : CharP (MvPowerSeries S Q) p := charP_of_injective_ringHom (f := C) C_injective p
  have hp2 : 2 ≤ p := hp.out.two_le
  have key : ∀ d x, order (d + 1) (φ₁ x - φ₂ x) := by
    intro d
    induction d with
    | zero => intro x; exact one_le_order_of_constantCoeff_eq_zero (by rw [map_sub, hc, sub_self])
    | succ d ih =>
      intro x
      obtain ⟨a, ha⟩ := hu.1 x
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine order.sum _ fun I _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow]
      have hm : φ₁ (∏ m, u m ^ (I m : ℕ)) = φ₂ (∏ m, u m ^ (I m : ℕ)) := by
        simp only [map_prod, map_pow, hu']
      rw [hm, ← mul_sub, ← sub_pow_char]
      have h1 := (order_zero_of_constantCoeff_ne_zero (φ₂ (∏ m, u m ^ (I m : ℕ)))).mul (order_pow_mul (ih (a I)) p)
      refine h1.mono ?_
      nlinarith
  ext x J
  have := key J.degree x J (by omega)
  rwa [map_sub, sub_eq_zero] at this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra
