import Mathlib
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite

namespace Desingularization.LogResolution

universe u v w

abbrev primeSubfield (k : Type u) [Field k] : Subfield k := ⊥

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem exists_natCast_eq_of_mem_primeSubfield (c : primeSubfield k) : ∃ n : ℕ, (c : k) = n := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hc : (c : k) ∈ (algebraMap (ZMod p) k).fieldRange := by
    rw [← Subfield.bot_eq_of_zMod_algebra (K := k) p]
    exact c.2
  obtain ⟨z, hz⟩ := hc
  refine ⟨z.val, ?_⟩
  rw [← hz]
  exact ZMod.cast_eq_val z

noncomputable def toPrimeSubfieldAlgHom {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →+* B) :
    A →ₐ[primeSubfield k] B :=
  { f with
    commutes' := fun c => by
      obtain ⟨n, hn⟩ := exists_natCast_eq_of_mem_primeSubfield k p c
      change f (algebraMap k A (c : k)) = algebraMap k B (c : k)
      rw [hn, map_natCast, map_natCast, map_natCast] }

@[simp] theorem toPrimeSubfieldAlgHom_apply {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →+* B) (x : A) : toPrimeSubfieldAlgHom k p f x = f x := rfl

end

end Desingularization.LogResolution
