import Mathlib

open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents

variable {r : ℕ}

def saturation (M : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∃ n : ℕ, 0 < n ∧ n • a ∈ M}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have : (n * m) • (a + b) = m • (n • a) + n • (m • b) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; ring
    rw [this]; exact M.add_mem (M.nsmul_mem ha m) (M.nsmul_mem hb n)

theorem mem_saturation_iff {M : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} :
    a ∈ saturation M ↔ ∃ n : ℕ, 0 < n ∧ n • a ∈ M :=
  Iff.rfl

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents
