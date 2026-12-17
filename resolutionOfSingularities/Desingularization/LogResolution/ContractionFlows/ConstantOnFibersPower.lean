import Desingularization.LogResolution.ContractionFlows.FiberIdealFinrank
open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

theorem exists_pow_eq_subst_of_constant_on_fibers (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hrad : IsRadicial p w)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hconst : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) →
      Desingularization.NonarchimedeanAnalysis.evalTsum a f = Desingularization.NonarchimedeanAnalysis.evalTsum a' f) :
    ∃ N : ℕ, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ N = subst w g := by
  have := hP.ac
  have hN : d ≤ p ^ d := (Nat.lt_pow_self hp.out.one_lt).le
  set A := basisCoeffs hB (f ^ p ^ d) with hA
  set E := basisCoeffs hB 1 with hE
  have hrel : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ c : P, ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (A i) = c * Desingularization.NonarchimedeanAnalysis.evalTsum z (E i) := by
    intro z hz
    obtain ⟨a, ha, haz⟩ := hB.exists_evalTsum_eq_of_isRadicial hp.out.pos hrad hz
    refine ⟨Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ d, fun i => ?_⟩
    have hmem := hB.pow_sub_C_mem_fiberIdeal hrad hf hconst hz ha haz hN
    have h0 := hB.evalTsum_basisCoeffs_eq_zero_of_mem_fiberIdeal hz hmem i
    have hsplit : f ^ p ^ d - C (Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ d) =
        f ^ p ^ d + subst w (C (-(Desingularization.NonarchimedeanAnalysis.evalTsum a f ^ p ^ d))) * 1 := by
      rw [hB.subst_C, mul_one, map_neg, sub_eq_add_neg]
    simp only at h0
    rw [hsplit, hB.basisCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_subst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one),
      hB.basisCoeffs_subst_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Pi.add_apply,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hB.hasBoundedCoeffs_basisCoeffs _ _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hB.hasBoundedCoeffs_basisCoeffs _ _)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hB.hasBoundedCoeffs_basisCoeffs _ _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C] at h0
    rw [← hA, ← hE] at h0
    linear_combination h0
  have hAEProportional : ∀ i l, A i * E l = A l * E i := by
    intro i l
    have hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A i) := hB.hasBoundedCoeffs_basisCoeffs _
    have hb' : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (E i) := hB.hasBoundedCoeffs_basisCoeffs _
    refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb i) (hb' l)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb l) (hb' i))) fun z hz => ?_)
    obtain ⟨c, hc⟩ := hrel z hz
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb i) (hb' l)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb l) (hb' i)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hb i) (hb' l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hb l) (hb' i), hc i, hc l]
    ring
  obtain ⟨l, hl, -⟩ := hB.exists_basisCoeffs_one_hasConstantNorm
  obtain ⟨hInvBounded, hH⟩ := hasBoundedCoeffs_inv_and_mul_inv_eq_one hl
  refine ⟨d, A l * (E l)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_basisCoeffs _ _) hInvBounded, ?_⟩
  have hAi : ∀ i, A i = A l * (E l)⁻¹ * E i := fun i => by
    calc A i = A i * (E l * (E l)⁻¹) := by rw [hE, hH, mul_one]
      _ = (A i * E l) * (E l)⁻¹ := by ring
      _ = A l * (E l)⁻¹ * E i := by rw [hAEProportional]; ring
  calc f ^ p ^ d = ∑ i, subst w (A i) * bas i := hB.eq_sum_subst_basisCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf _)
    _ = ∑ i, subst w (A l * (E l)⁻¹) * (subst w (E i) * bas i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hAi i, hB.subst_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_basisCoeffs _ _) hInvBounded) (hB.hasBoundedCoeffs_basisCoeffs _ _), mul_assoc]
    _ = subst w (A l * (E l)⁻¹) := by
        rw [← Finset.mul_sum, hE, ← hB.one_eq_sum_basisCoeffs, mul_one]

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber
