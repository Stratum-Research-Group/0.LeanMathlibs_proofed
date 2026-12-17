import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {S : Type*} [CommRing S] {a : S → ℝ}
theorem IsMulUltrametricSeminorm.map_pow (h : IsMulUltrametricSeminorm a) (x : S) (n : ℕ) : a (x ^ n) = a x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ n ih => rw [pow_succ, h.mul, ih, pow_succ]
end

section
variable {k L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field L] [Algebra k L]

theorem isMulUltrametricSeminorm_toFun (η : SeminormPoint vk L) : IsMulUltrametricSeminorm (fun y : η.R => η.v y) :=
  ⟨fun y => η.nonneg _, toFun_zero η, η.one, fun y z => η.mul _ y.2 _ z.2, fun y z => η.add _ y.2 _ z.2⟩

theorem toFun_le_one_of_isIntegral (η : SeminormPoint vk L) {D : Subalgebra vk.integer L} (hD : D ≤ η.R) (h1 : ∀ y ∈ D, η.v y ≤ 1) {x : L} (hx : x ∈ η.R)
    (hint : IsIntegral D x) : η.v x ≤ 1 := by
  obtain ⟨p, hmon, hp⟩ := hint
  have hA := isMulUltrametricSeminorm_toFun η
  set n := p.natDegree
  have hsum := hmon.as_sum
  have heq : x ^ n + ∑ j ∈ Finset.range n, ((p.coeff j : D) : L) * x ^ j = 0 := by
    have : Polynomial.aeval x p = 0 := by rw [Polynomial.aeval_def]; exact hp
    rw [hsum] at this
    simpa [map_add, map_sum, Polynomial.aeval_X, Polynomial.aeval_C] using this
  let y : η.R := ⟨x, hx⟩
  let c : ℕ → η.R := fun j => ⟨(p.coeff j : L), hD (p.coeff j).2⟩
  have heqT : y ^ n + ∑ j ∈ Finset.range n, c j * y ^ j = 0 := by
    apply Subtype.ext
    simpa [y, c] using heq
  by_contra hlt
  push Not at hlt
  have hy : 1 < (fun z : η.R => η.v z) y := hlt
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, pow_zero, Finset.sum_range_zero, add_zero] at heqT
    exact one_ne_zero heqT
  have hyn : y ^ n = -(∑ j ∈ Finset.range n, c j * y ^ j) := eq_neg_of_add_eq_zero_left heqT
  have hb : (fun z : η.R => η.v z) (∑ j ∈ Finset.range n, c j * y ^ j) ≤ η.v x ^ (n - 1) := by
    apply hA.map_sum_le _ _ (pow_nonneg (η.nonneg x) _)
    intro j hj
    rw [Finset.mem_range] at hj
    show η.v ((c j * y ^ j : η.R) : L) ≤ _
    have e1 := hA.mul (c j) (y ^ j)
    have e2 := hA.map_pow y j
    rw [e1, e2]
    have hc : η.v (c j : L) ≤ 1 := h1 _ (p.coeff j).2
    calc η.v (c j : L) * η.v (y : L) ^ j ≤ 1 * η.v x ^ j :=
          mul_le_mul hc (le_refl _) (pow_nonneg (η.nonneg _) _) zero_le_one
      _ ≤ η.v x ^ (n - 1) := by rw [one_mul]; exact pow_le_pow_right₀ hlt.le (by omega)
  have e3 := hA.map_pow y n
  rw [hyn, hA.map_neg] at e3
  have hb' : η.v ((∑ j ∈ Finset.range n, c j * y ^ j : η.R) : L) ≤ η.v x ^ (n - 1) := hb
  rw [e3] at hb'
  have : η.v x ^ (n - 1) < η.v x ^ n := pow_lt_pow_right₀ hlt (by omega)
  have e4 : η.v (y : L) = η.v x := rfl
  rw [e4] at hb'
  linarith
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
