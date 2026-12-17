import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.JacobianMinorNorms
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

namespace FrobeniusTeichmuller

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem eq_zero_of_p_mul_eq_zero (x : WittVector p O) (h : (p : WittVector p O) * x = 0) : x = 0 := by
  have h2 : WittVector.verschiebung (WittVector.frobenius x) = 0 := by
    rw [WittVector.verschiebung_frobenius, mul_comm, h]
  have h3 : WittVector.frobenius x = 0 :=
    WittVector.verschiebung_injective p O (h2.trans (map_zero _).symm)
  exact (WittVector.frobenius_bijective p O).1 (by rw [h3, map_zero])

theorem exists_eq_p_mul_of_coeff_zero (w : WittVector p O) (h : w.coeff 0 = 0) :
    ∃ y, w = (p : WittVector p O) * y := by
  obtain ⟨z, hz⟩ := (WittVector.frobenius_bijective p O).2 (w.shift (Nat.succ 0))
  refine ⟨z, ?_⟩
  have e := WittVector.verschiebung_shift w 0 (by
    intro i hi
    rw [Nat.lt_one_iff.1 hi]
    exact h)
  have e0 : w.shift 0 = w := by
    ext n
    rw [WittVector.shift_coeff, zero_add]
  rw [mul_comm, ← WittVector.verschiebung_frobenius, hz, e, e0]

theorem exists_frobenius_eq_pow_add_p_mul (x : WittVector p O) : ∃ y, WittVector.frobenius x = x ^ p + (p : WittVector p O) * y := by
  obtain ⟨y, hy⟩ := exists_eq_p_mul_of_coeff_zero (WittVector.frobenius x - x ^ p) (by
    have : WittVector.constantCoeff (WittVector.frobenius x - x ^ p) = 0 := by
      rw [map_sub, map_pow]
      simp [WittVector.coeff_frobenius_charP]
    simpa using this)
  exact ⟨y, by rw [← hy]; ring⟩

end FrobeniusTeichmuller
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
