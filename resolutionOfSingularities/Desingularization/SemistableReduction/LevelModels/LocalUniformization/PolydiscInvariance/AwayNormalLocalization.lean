import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ValuationCentersAndLocalizations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ColonIdealLocalizationAway
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace ExistsCenterOfValuation
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_away (z : Subalgebra vk.integer K) (f : K) : z ≤ away z f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (z : Subalgebra vk.integer K) (f : K) : f⁻¹ ∈ away z f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem exists_isIntegral_pow_mul_of_isIntegral {A B : Subalgebra vk.integer K} (hAB : A ≤ B) {f : K} (hfA : f ∈ A)
    (hm : ∀ b ∈ B, ∃ n : ℕ, f ^ n * b ∈ A) {x : K} (hx : IsIntegral B x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hpm, hp⟩ := hx
  choose n hn using fun i => hm (p.coeff i) (p.coeff i).2
  let N := (Finset.range (p.natDegree + 1)).sup n
  have hN : ∀ i ≤ p.natDegree, f ^ N * (p.coeff i : K) ∈ A := by
    intro i hi
    have : n i ≤ N := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [← Nat.sub_add_cancel this, pow_add, mul_assoc]
    exact A.mul_mem (A.pow_mem hfA _) (hn i)
  have hfB : f ^ N ∈ B := hAB (A.pow_mem hfA _)
  let s : B := ⟨f ^ N, hfB⟩
  refine ⟨N, ?_⟩
  have hq : p.scaleRoots s ∈ Polynomial.lifts (Subalgebra.inclusion hAB).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    suffices h : ((p.coeff i * s ^ (p.natDegree - i) : B) : K) ∈ A from ⟨⟨_, h⟩, Subtype.ext rfl⟩
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨m, hm'⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hm']
      have e : ((p.coeff i * s ^ (m + 1) : B) : K) = (f ^ N * p.coeff i) * (f ^ N) ^ m := by
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, s]; ring
      rw [e]; exact A.mul_mem (hN i h.le) (A.pow_mem (A.pow_mem hfA _) _)
    · subst h
      have e1 : p.coeff p.natDegree = 1 := hpm
      rw [e1, Nat.sub_self, pow_zero, mul_one]; exact A.one_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact A.zero_mem
  obtain ⟨q, hqmap, -, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hq ((Polynomial.monic_scaleRoots_iff s).2 hpm)
  refine ⟨q, hqm, ?_⟩
  have h0 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap B K) (s := s) hp
  rw [← hqmap, Polynomial.eval₂_map] at h0
  exact h0

end ExistsCenterOfValuation

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem awayCoherentNormalLocalization (hB : SpecLocalizationProperties vk) : AwayCoherentNormalLocalization vk := by
  intro K _ _ z f hz hf hf0
  obtain ⟨-, hzN, -, hzC, -⟩ := hB.pt hz
  have hm : ∀ x ∈ away z f, ∃ n : ℕ, f ^ n * x ∈ z := fun x hx => (hB.mem_away hf hf0).1 hx
  refine ⟨CommutativeAlgebra.CoherenceUnderLocalization.fg_inf_and_fg_colon_away hf hf0 hzC, ?_, ?_⟩
  · intro x hx
    obtain ⟨N, hN⟩ := ExistsCenterOfValuation.exists_isIntegral_pow_mul_of_isIntegral (ExistsCenterOfValuation.le_away z f) hf hm hx
    exact (hB.mem_away hf hf0).2 ⟨N, hzN _ hN⟩
  · obtain ⟨C, hC, hzCs⟩ := hz
    have hCz := (hB.spec_iff.1 hzCs).2
    have hzaw := ExistsCenterOfValuation.le_away z f
    have hUm : ∀ {x : K}, IsUnitIn z x → IsUnitIn (away z f) x := fun hx => ⟨hzaw hx.1, hx.2.1, hzaw hx.2.2⟩
    have hUmul : ∀ {x y : K}, IsUnitIn (away z f) x → IsUnitIn (away z f) y → IsUnitIn (away z f) (x * y) := fun hx hy =>
      ⟨(away z f).mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact (away z f).mul_mem hx.2.2 hy.2.2⟩
    have hUpow : ∀ {x : K} (n : ℕ), IsUnitIn (away z f) x → IsUnitIn (away z f) (x ^ n) := fun n hx =>
      ⟨(away z f).pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact (away z f).pow_mem hx.2.2 n⟩
    have hfU : IsUnitIn (away z f) f := ⟨hzaw hf, hf0, ExistsCenterOfValuation.inv_mem_away z f⟩
    refine ⟨C, hC.1, hC.2.1, hCz.1.trans hzaw, fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hm x hx
    obtain ⟨a1, ha1, b1, hb1, hb1u, ef⟩ := hCz.2 f hf
    obtain ⟨a2, ha2, b2, hb2, hb2u, ex⟩ := hCz.2 _ hn
    have hb10 : b1 ≠ 0 := hb1u.2.1
    have hb20 : b2 ≠ 0 := hb2u.2.1
    have ha1f : a1 = f * b1 := by rw [ef, div_mul_cancel₀ _ hb10]
    refine ⟨a2 * b1 ^ n, C.mul_mem ha2 (C.pow_mem hb1 n), b2 * a1 ^ n, C.mul_mem hb2 (C.pow_mem ha1 n), ?_, ?_⟩
    · rw [ha1f]; exact hUmul (hUm hb2u) (hUpow n (hUmul hfU (hUm hb1u)))
    · have e2 : f ^ n * x * b2 = a2 := by rw [ex, div_mul_cancel₀ _ hb20]
      rw [← e2, ha1f, mul_pow, eq_div_iff (mul_ne_zero hb20 (mul_ne_zero (pow_ne_zero n hf0) (pow_ne_zero n hb10)))]
      ring

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
