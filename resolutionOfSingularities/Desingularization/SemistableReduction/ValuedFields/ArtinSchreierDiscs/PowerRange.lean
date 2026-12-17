import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UniformNilpotency
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

theorem pow_mem_range (hP : LargeAction k P) {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hrad : radical p w)
    {f : series j P} (hf : IsBounded f)
    (hconst : ∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (w m) = evalAt a' (w m)) →
      evalAt a f = evalAt a' f) :
    ∃ N : ℕ, ∃ g : series j P, IsBounded g ∧ f ^ p ^ N = subst w g := by
  have := hP.ac
  have hN : d ≤ p ^ d := (Nat.lt_pow_self hp.out.one_lt).le
  set A := coeff hB (f ^ p ^ d) with hA
  set E := coeff hB 1 with hE
  have hrel : ∀ z, IsInDomain z → ∃ c : P, ∀ i, evalAt z (A i) = c * evalAt z (E i) := by
    intro z hz
    obtain ⟨a, ha, haz⟩ := hB.exists_point hp.out.pos hrad hz
    refine ⟨evalAt a f ^ p ^ d, fun i => ?_⟩
    have hmem := hB.fiber_pow_mem hrad hf hconst hz ha haz hN
    have h0 := hB.evalHom_of_mem hz hmem i
    have hsplit : f ^ p ^ d - C (evalAt a f ^ p ^ d) =
        f ^ p ^ d + subst w (C (-(evalAt a f ^ p ^ d))) * 1 := by
      rw [hB.map_C, mul_one, _root_.map_neg, sub_eq_add_neg]
    simp only at h0
    rw [hsplit, hB.coeff_add (hasBoundedCoeffs_pow hf _) (hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_map (hasBoundedCoeffs_C _)) hasBoundedCoeffs_one),
      hB.coeff_map_mul (hasBoundedCoeffs_C _) hasBoundedCoeffs_one, Pi.add_apply,
      eval_add hz (hB.coeff_bounded _ _) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hB.coeff_bounded _ _)),
      eval_mul hz (hasBoundedCoeffs_C _) (hB.coeff_bounded _ _), eval_C] at h0
    rw [← hA, ← hE] at h0
    linear_combination h0
  have hAE : ∀ i l, A i * E l = A l * E i := by
    intro i l
    have hb : ∀ i, IsBounded (A i) := hB.coeff_bounded _
    have hb' : ∀ i, IsBounded (E i) := hB.coeff_bounded _
    refine sub_eq_zero.1 (eq_zero_of_forall_evalAt_eq_zero_of_large hP
      (hasBoundedCoeffs_sub (hasBoundedCoeffs_mul (hb i) (hb' l)) (hasBoundedCoeffs_mul (hb l) (hb' i))) fun z hz => ?_)
    obtain ⟨c, hc⟩ := hrel z hz
    rw [eval_sub hz (hasBoundedCoeffs_mul (hb i) (hb' l)) (hasBoundedCoeffs_mul (hb l) (hb' i)),
      eval_mul hz (hb i) (hb' l), eval_mul hz (hb l) (hb' i), hc i, hc l]
    ring
  obtain ⟨l, hl, -⟩ := hB.exists_expansion
  obtain ⟨hHB, hH⟩ := norm_inv_const hl
  refine ⟨d, A l * (E l)⁻¹, hasBoundedCoeffs_mul (hB.coeff_bounded _ _) hHB, ?_⟩
  have hAi : ∀ i, A i = A l * (E l)⁻¹ * E i := fun i => by
    calc A i = A i * (E l * (E l)⁻¹) := by rw [hE, hH, mul_one]
      _ = (A i * E l) * (E l)⁻¹ := by ring
      _ = A l * (E l)⁻¹ * E i := by rw [hAE]; ring
  calc f ^ p ^ d = ∑ i, subst w (A i) * bas i := hB.coeff_spec (hasBoundedCoeffs_pow hf _)
    _ = ∑ i, subst w (A l * (E l)⁻¹) * (subst w (E i) * bas i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hAi i, hB.map_mul (hasBoundedCoeffs_mul (hB.coeff_bounded _ _) hHB) (hB.coeff_bounded _ _), mul_assoc]
    _ = subst w (A l * (E l)⁻¹) := by
        rw [← Finset.mul_sum, hE, ← hB.one_eq, mul_one]

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber
