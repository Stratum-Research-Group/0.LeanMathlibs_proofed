import Mathlib
import Desingularization.LocalUniformization.PerfectBaseField

namespace Desingularization.LogResolution

class FrobeniusFinite (k : Type*) [Field k] : Prop where
  finite : (frobenius k (ringExpChar k)).Finite

theorem frobenius_congr_expChar (k : Type*) [CommRing k] {q q' : ℕ} [ExpChar k q] [ExpChar k q'] (h : q = q') :
    frobenius k q = frobenius k q' := by
  subst h; rfl

theorem FrobeniusFinite.iff_finite_frobenius (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    FrobeniusFinite k ↔ (frobenius k p).Finite := by
  have : ExpChar k p := ExpChar.prime Fact.out
  rw [← frobenius_congr_expChar k (ringExpChar.eq k p)]
  exact ⟨fun h => h.1, fun h => ⟨h⟩⟩

theorem FrobeniusFinite.finite_frobenius_of_charP (k : Type*) [Field k] [FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    (frobenius k p).Finite := (FrobeniusFinite.iff_finite_frobenius k p).1 inferInstance

theorem FrobeniusFinite.of_perfectField (k : Type*) [Field k] [PerfectField k] : FrobeniusFinite k := by
  refine ⟨RingHom.Finite.of_surjective _ ?_⟩
  have : PerfectRing k (ringExpChar k) := PerfectField.toPerfectRing (ringExpChar k)
  exact surjective_frobenius k (ringExpChar k)

instance (priority := 90) FrobeniusFinite.instFrobeniusFiniteOfPerfectBase (k : Type*) [Field k] [Desingularization.PerfectBaseField k] : FrobeniusFinite k :=
  FrobeniusFinite.of_perfectField k

instance FrobeniusFinite.instFrobeniusFiniteZMod (p : ℕ) [Fact p.Prime] : FrobeniusFinite (ZMod p) := FrobeniusFinite.of_perfectField _

theorem FrobeniusFinite.of_moduleFinite (k K : Type*) [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [FrobeniusFinite k] : FrobeniusFinite K := by
  have : CharP K p := (Algebra.charP_iff k K p).1 inferInstance
  have : ExpChar k p := ExpChar.prime Fact.out
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [FrobeniusFinite.iff_finite_frobenius K p]
  have hc : (frobenius K p).comp (algebraMap k K) = (algebraMap k K).comp (frobenius k p) := by
    ext x; simp [frobenius_def, map_pow]
  apply RingHom.Finite.of_comp_finite (f := algebraMap k K)
  rw [hc]
  exact RingHom.Finite.comp (RingHom.finite_algebraMap.2 inferInstance) (FrobeniusFinite.finite_frobenius_of_charP k p)

end Desingularization.LogResolution
