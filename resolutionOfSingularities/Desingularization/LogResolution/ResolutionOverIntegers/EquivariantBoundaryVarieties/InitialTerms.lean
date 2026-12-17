import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Polynomial
universe u

namespace CubeExtension
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem sum_coeff_eq_zero_of_transcendental {μ : K'} (htr : Transcendental K μ) (hμ : μ ≠ 0) {ι : Type*} (s : Finset ι) (e : ι → ℤ)
    (y : ι → K) (h : ∑ i ∈ s, μ ^ e i * algebraMap K K' (y i) = 0) (n : ℤ) :
    ∑ i ∈ s with e i = n, y i = 0 := by
  classical
  set N : ℕ := ∑ i ∈ s, (e i).natAbs with hNdef
  have hN : ∀ i ∈ s, 0 ≤ e i + N := by
    intro i hi
    have : (e i).natAbs ≤ N :=
      Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  let P : K[X] := ∑ i ∈ s, C (y i) * X ^ (e i + N).toNat
  have hP : aeval μ P = 0 := by
    have : aeval μ P = μ ^ (N : ℤ) * ∑ i ∈ s, μ ^ e i * algebraMap K K' (y i) := by
      simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hN i hi), zpow_add₀ hμ]; ring
    rw [this, h, mul_zero]
  have hP0 : P = 0 := (transcendental_iff.1 htr) P hP
  by_cases hn : 0 ≤ n + N
  · have hc := congrArg (fun Q : K[X] => Q.coeff (n + N).toNat) hP0
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans hc
    have hiff : e i = n ↔ (n + N).toNat = (e i + N).toNat := by
      constructor
      · rintro rfl; rfl
      · intro h1
        have h2 := congrArg (fun t : ℕ => (t : ℤ)) h1
        simp only [Int.toNat_of_nonneg hn, Int.toNat_of_nonneg (hN i hi)] at h2
        omega
    simp only [hiff]
  · rw [Finset.sum_eq_zero]
    intro i hi
    rw [Finset.mem_filter] at hi
    have := hN i hi.1
    omega

variable {j : ℕ} (G : TorusGrading k K j) (μ : K')

theorem mem_extendedGradingPiece {m : Fin (j + 1) → ℤ} {x : K'} :
    x ∈ extendedGradingPiece G μ m ↔ ∃ y ∈ G.pc (Fin.init m), μ ^ (m (Fin.last j)) * algebraMap K K' y = x := by
  simp only [extendedGradingPiece, Submodule.mem_map]
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, by simp⟩

theorem init_add (m m' : Fin (j + 1) → ℤ) : Fin.init (m + m') = Fin.init m + Fin.init m' := rfl
theorem init_neg (m : Fin (j + 1) → ℤ) : Fin.init (-m) = -Fin.init m := rfl
theorem init_zero : Fin.init (0 : Fin (j + 1) → ℤ) = 0 := rfl
end CubeExtension
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
