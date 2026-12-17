import Mathlib
import Desingularization.LocalUniformization.PerfectBaseField

namespace Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite

universe u

variable (K : Type u) [Field K]

instance instPerfectFieldBot : PerfectField (⊥ : Subfield K) := by
  obtain ⟨q, hq⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K q with hp | h0
  · have : Fact q.Prime := ⟨hp⟩
    let _ : Algebra (ZMod q) K := ZMod.algebra K q
    have hb := Subfield.bot_eq_of_zMod_algebra (K := K) q
    have : Finite ((algebraMap (ZMod q) K).fieldRange) :=
      (show ((algebraMap (ZMod q) K).fieldRange : Set K).Finite by
        rw [RingHom.coe_fieldRange]; exact Set.finite_range _).to_subtype
    have : Finite (⊥ : Subfield K) := hb ▸ this
    infer_instance
  · subst h0
    have : CharZero K := CharP.charP_to_charZero K
    have : CharZero (⊥ : Subfield K) := ⟨fun a b h => by
      have := congrArg (fun x : (⊥ : Subfield K) => (x : K)) h
      simpa using this⟩
    infer_instance

instance instPerfectBaseFieldBot : Desingularization.PerfectBaseField (⊥ : Subfield K) := Desingularization.PerfectBaseField.of_perfectField _

instance instPerfectBaseFieldULiftZMod (p : ℕ) [Fact p.Prime] : Desingularization.PerfectBaseField (ULift.{u} (ZMod p)) := Desingularization.PerfectBaseField.of_perfectField _

end Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite
