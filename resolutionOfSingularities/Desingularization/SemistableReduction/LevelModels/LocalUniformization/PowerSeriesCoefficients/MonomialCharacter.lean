import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {z : Subalgebra vk.integer K} [IsLocalRing z] {σ : Type}
variable (τ : K →ₐ[k] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)}

noncomputable def monomialCharacter (a : Fin r → ℤ) : ResidueSeriesFractionField z σ := normalizedReduction τ (LogCharts.laurentMonomial e a)

variable {τ e}
variable (hS : ∀ a ∈ Q, ScalesByUnit (z : Set K) τ (LogCharts.laurentMonomial e a))
include hS

lemma monomialCharacter_add {a b : Fin r → ℤ} (ha : a ∈ Q) (hb : b ∈ Q) :
    monomialCharacter (z := z) τ e (a + b) = monomialCharacter τ e a * monomialCharacter τ e b := by
  unfold monomialCharacter
  rw [laurentMonomial_add, normalizedReduction_mul τ (hasCoeffsIn_and_hasUnitCoeff_of_scalesByUnit τ (hS a ha) (laurentMonomial_ne_zero e a)).1
    (hasCoeffsIn_and_hasUnitCoeff_of_scalesByUnit τ (hS b hb) (laurentMonomial_ne_zero e b)).1]

lemma monomialCharacter_ne_zero {a : Fin r → ℤ} (ha : a ∈ Q) : monomialCharacter (z := z) τ e a ≠ 0 :=
  normalizedReduction_ne_zero τ (hS a ha) (laurentMonomial_ne_zero e a)

lemma monomialCharacter_div_eq_of_sub_eq {b b' c c' : Fin r → ℤ} (hb : b ∈ Q) (hb' : b' ∈ Q) (hc : c ∈ Q) (hc' : c' ∈ Q)
    (h : b - b' = c - c') : monomialCharacter (z := z) τ e b / monomialCharacter τ e b' = monomialCharacter τ e c / monomialCharacter τ e c' := by
  rw [div_eq_div_iff (monomialCharacter_ne_zero hS hb') (monomialCharacter_ne_zero hS hc'), ← monomialCharacter_add hS hb hc',
    ← monomialCharacter_add hS hc hb']
  rw [sub_eq_sub_iff_add_eq_add] at h
  rw [h]

omit hS in
lemma monomialCharacter_zero : monomialCharacter (z := z) τ e 0 = 1 := by
  unfold monomialCharacter
  rw [laurentMonomial_zero, normalizedReduction_one]

theorem isAlgebraicOverAdjoin_monomialCharacter {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (ht : ∀ j : Fin r, ∃ b ∈ Q, ∃ b' ∈ Q, b - b' = Pi.single j 1 ∧ ∃ i, s i = monomialCharacter τ e b / monomialCharacter τ e b')
    {a : Fin r → ℤ} (ha : a ∈ Q) : IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (monomialCharacter τ e a) := by
  have rep : ∀ a : Fin r → ℤ, ∃ b ∈ Q, ∃ b' ∈ Q, a = b - b' := by
    intro a
    have hmem : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hgen ▸ AddSubgroup.mem_top a
    induction hmem using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, (sub_zero x).symm⟩
    | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, (sub_zero 0).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨b1, hb1, b1', hb1', rfl⟩ := hx
      obtain ⟨b2, hb2, b2', hb2', rfl⟩ := hy
      exact ⟨b1 + b2, Q.add_mem hb1 hb2, b1' + b2', Q.add_mem hb1' hb2', by abel⟩
    | neg x _ hx =>
      obtain ⟨b, hb, b', hb', rfl⟩ := hx
      exact ⟨b', hb', b, hb, by abel⟩
  let P : (Fin r → ℤ) → Prop := fun a =>
    ∀ b ∈ Q, ∀ b' ∈ Q, a = b - b' → IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (monomialCharacter τ e b / monomialCharacter τ e b')
  let H : AddSubgroup (Fin r → ℤ) :=
    { carrier := {a | P a}
      add_mem' := by
        intro a1 a2 (h1 : P a1) (h2 : P a2) b hb b' hb' heq
        obtain ⟨c1, hc1, c1', hc1', rfl⟩ := rep a1
        obtain ⟨c2, hc2, c2', hc2', rfl⟩ := rep a2
        have : monomialCharacter (z := z) τ e b / monomialCharacter τ e b' =
            (monomialCharacter τ e c1 / monomialCharacter τ e c1') * (monomialCharacter τ e c2 / monomialCharacter τ e c2') := by
          rw [monomialCharacter_div_eq_of_sub_eq hS hb hb' (Q.add_mem hc1 hc2) (Q.add_mem hc1' hc2') (by rw [← heq]; abel),
            monomialCharacter_add hS hc1 hc2, monomialCharacter_add hS hc1' hc2', mul_div_mul_comm]
        rw [this]
        exact isAlgebraicOverAdjoin_mul (h1 c1 hc1 c1' hc1' rfl) (h2 c2 hc2 c2' hc2' rfl)
      zero_mem' := by
        intro b hb b' hb' heq
        rw [sub_eq_zero.mp heq.symm, div_self (monomialCharacter_ne_zero hS hb')]
        exact isAlgebraicOverAdjoin_one
      neg_mem' := by
        intro a (h : P a) b hb b' hb' heq
        have h' : a = b' - b := by rw [← neg_sub, ← heq, neg_neg]
        have := isAlgebraicOverAdjoin_inv (h b' hb' b hb h')
        rwa [inv_div] at this }
  have hsingle : ∀ j : Fin r, (Pi.single j 1 : Fin r → ℤ) ∈ H := by
    intro j b hb b' hb' heq
    obtain ⟨bj, hbj, bj', hbj', hd, i, hi⟩ := ht j
    rw [monomialCharacter_div_eq_of_sub_eq hS hb hb' hbj hbj' (heq.symm.trans hd.symm), ← hi]
    exact isAlgebraicOverAdjoin_generator s i
  have hall : ∀ a : Fin r → ℤ, a ∈ H := by
    intro a
    rw [← Finset.univ_sum_single a]
    refine sum_mem (fun j _ => ?_)
    have : (Pi.single j (a j) : Fin r → ℤ) = a j • (Pi.single j 1 : Fin r → ℤ) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this]
    exact zsmul_mem (hsingle j) (a j)
  have := hall a a ha 0 Q.zero_mem (sub_zero a).symm
  rwa [monomialCharacter_zero, div_one] at this

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
