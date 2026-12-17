import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite

namespace Desingularization.LogResolution

class FFiniteCharPos (k : Type*) [Field k] : Prop extends FrobeniusFinite k where
  pos : 1 < ringExpChar k

theorem FFiniteCharPos.of_charP_of_frobeniusFinite (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [h : FrobeniusFinite k] : FFiniteCharPos k :=
  { h with
    pos := by
      have : ExpChar k p := ExpChar.prime Fact.out
      rw [ringExpChar.eq k p]
      exact (Fact.out : p.Prime).one_lt }

theorem ringExpChar_prime_and_charP_of_one_lt (K : Type*) [Field K] (h : 1 < ringExpChar K) :
    (ringExpChar K).Prime ∧ CharP K (ringExpChar K) := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  rw [ringExpChar.eq K q] at h ⊢
  cases hq with
  | zero => exact absurd h (lt_irrefl 1)
  | prime hp => exact ⟨hp, inferInstance⟩

theorem ringExpChar_eq_of_algebra (k K : Type*) [Field k] [Field K] [Algebra k K] :
    ringExpChar K = ringExpChar k := by
  obtain ⟨q, hq⟩ := ExpChar.exists k
  have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  rw [ringExpChar.eq K q, ringExpChar.eq k q]

end Desingularization.LogResolution
