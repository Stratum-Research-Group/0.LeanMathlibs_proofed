import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

namespace Desingularization.FunctorialResolution.NormComparison

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {κ : Type u} [Field κ]

lemma normMap_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

end Desingularization.FunctorialResolution.NormComparison
