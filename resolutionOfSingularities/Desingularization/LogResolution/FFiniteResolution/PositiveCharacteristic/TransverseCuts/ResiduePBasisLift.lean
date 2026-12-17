import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.UnitMonomialExponents
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueBasisWithExponent
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem radicalIn_mul_eq_of_mul_eq_unit_mul_prod_pow {R : Subalgebra k K} {φ X w U : K} {n : ℕ} (V : Fin n → K) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (hX : X ∈ R) (hV : ∀ i, V i ∈ R) (hφ : φ ∈ R) (hw : IsUnitIn R w) (hU : IsUnitIn R U)
    (heq : φ * w = U * ∏ i, V i ^ a i) : radicalIn R {φ * X} = radicalIn R {X * ∏ i, V i} := by
  have hVR : (∏ i, V i) ∈ R := prod_mem fun i _ => hV i
  have hw' : w * w⁻¹ = 1 := mul_inv_cancel₀ hw.2.1
  have hU' : U * U⁻¹ = 1 := mul_inv_cancel₀ hU.2.1
  apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts.radicalIn_eq_of_mem
  · rintro _ rfl; exact mul_mem hφ hX
  · rintro _ rfl; exact mul_mem hX hVR
  · rintro _ rfl
    refine ⟨mul_mem hφ hX, 1, ?_⟩
    have hR2 : (∏ i, V i ^ (a i - 1)) ∈ R := prod_mem fun i _ => pow_mem (hV i) _
    have hPR : ∏ i, V i ^ a i = (∏ i, V i) * ∏ i, V i ^ (a i - 1) := by
      rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _
      rw [← pow_succ', Nat.sub_add_cancel (ha i)]
    rw [hPR] at heq
    refine Submodule.mem_span_singleton.2 ⟨⟨U * w⁻¹ * ∏ i, V i ^ (a i - 1),
      mul_mem (mul_mem hU.1 hw.2.2) hR2⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    simp only
    linear_combination (-(X * w⁻¹)) * heq + (X * φ) * hw'
  · rintro _ rfl
    refine ⟨mul_mem hX hVR, (∑ i, a i) + 1, ?_⟩
    have hle : ∀ i, a i ≤ (∑ j, a j) + 1 := fun i =>
      (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)
    have hQR : (∏ i, V i ^ ((∑ j, a j) + 1 - a i)) ∈ R := prod_mem fun i _ => pow_mem (hV i) _
    have hPQ : (∏ i, V i) ^ ((∑ j, a j) + 1) =
        (∏ i, V i ^ a i) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _
      rw [← pow_add, Nat.add_sub_cancel' (hle i)]
    refine Submodule.mem_span_singleton.2 ⟨⟨w * U⁻¹ * X ^ (∑ j, a j) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i),
      mul_mem (mul_mem (mul_mem hw.1 hU.2.2) (pow_mem hX _)) hQR⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_pow, hPQ]
    simp only
    linear_combination (U⁻¹ * X * X ^ (∑ j, a j) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i)) * heq +
      (X * X ^ (∑ j, a j) * (∏ i, V i ^ a i) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i)) * hU'

variable {B ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isResiduePBasisLift_of_isResiduePBasisLift_residueImage (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) {d : ℕ} (W : Fin d → B)
    (hres : IsResiduePBasisLift (residueImage ρ B) (fun l => restrictResidue ρ h (W l))) : IsResiduePBasisLift B (fun l => (W l : K)) :=
  isResiduePBasisLift_of_residueImage hB hρ h W hres
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
