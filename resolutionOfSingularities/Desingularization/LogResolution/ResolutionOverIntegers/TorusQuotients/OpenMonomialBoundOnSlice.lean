import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubfieldRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem localSeminorm_pow (w : LocalSeminorm k K) (x : K) (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]
end

theorem exp_log_div_sub_pow_mul_pow_eq (na nb : ℝ) (Da Db : ℕ) (hna : 0 < na) (hnb : 0 < nb) (hDa : 1 ≤ Da) (hDb : 1 ≤ Db) :
    Real.exp (Real.log na / Da - Real.log nb / Db) ^ (Da * Db) * nb ^ Da = na ^ Db := by
  have hDa' : (Da : ℝ) ≠ 0 := by positivity
  have hDb' : (Db : ℝ) ≠ 0 := by positivity
  rw [← Real.exp_nat_mul]
  have : ((Da * Db : ℕ) : ℝ) * (Real.log na / Da - Real.log nb / Db) = Db * Real.log na - Da * Real.log nb := by
    push_cast; field_simp
  rw [this, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hna, Real.exp_log hnb]
  exact div_mul_cancel₀ _ (pow_ne_zero _ hnb.ne')

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
