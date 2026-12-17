import Desingularization.BoundedPowerSeries.BoundedSeriesSupNorm
open MvPowerSeries
open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PolydiscAutomorphisms.SubstitutionInverse

section
variable {E : Type u} [NormedField E] {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]
  {S : Type} [Fintype S] [DecidableEq S] {Q : Type u} [CommRing Q] [CharP Q p]

lemma orderGE_pow {d : ℕ} {f : MvPowerSeries S Q} (hf : OrderGE d f) : ∀ k : ℕ, OrderGE (d * k) (f ^ k)
  | 0 => by simpa using orderGE_zero_left (1 : MvPowerSeries S Q)
  | k + 1 => by
    rw [pow_succ, Nat.mul_succ]
    exact (orderGE_pow hf k).mul hf

theorem ringHom_ext_of_isOrthonormalPBasis (u : ι → E) (hu : IsOrthonormalPBasis p u) (φ₁ φ₂ : E →+* MvPowerSeries S Q)
    (hc : ∀ x, constantCoeff (φ₁ x) = constantCoeff (φ₂ x)) (hu' : ∀ i, φ₁ (u i) = φ₂ (u i)) :
    φ₁ = φ₂ := by
  have : CharP (MvPowerSeries S Q) p := charP_of_injective_ringHom (f := C) C_injective p
  have hp2 : 2 ≤ p := hp.out.two_le
  have key : ∀ d x, OrderGE (d + 1) (φ₁ x - φ₂ x) := by
    intro d
    induction d with
    | zero =>
      intro x
      exact orderGE_one_of_constantCoeff_eq_zero (by rw [map_sub, hc, sub_self])
    | succ d ih =>
      intro x
      obtain ⟨a, ha⟩ := hu.1 x
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine OrderGE.sum _ fun I _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow]
      have hm : φ₁ (∏ m, u m ^ (I m : ℕ)) = φ₂ (∏ m, u m ^ (I m : ℕ)) := by
        simp only [map_prod, map_pow, hu']
      rw [hm, ← mul_sub, ← sub_pow_char]
      have h1 := (orderGE_zero_left (φ₂ (∏ m, u m ^ (I m : ℕ)))).mul (orderGE_pow (ih (a I)) p)
      refine h1.mono ?_
      nlinarith
  ext x J
  have h := key J.degree x J (by omega)
  rwa [map_sub, sub_eq_zero] at h

end
end Desingularization.PolydiscAutomorphisms.SubstitutionInverse
