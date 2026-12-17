import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Displacement
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Displacement
open IsUltrametricDist Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [CharP E p]

lemma norm_natCast_le (n : ℕ) : ‖(n : E)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) n

lemma norm_natCast_eq_one [hp : Fact p.Prime] {n : ℕ} (hn : (n : E) ≠ 0) : ‖(n : E)‖ = 1 := by
  have hz : ((n : ZMod p) : ZMod p) ≠ 0 := by
    intro h; apply hn; rw [← map_natCast (ZMod.castHom (dvd_refl p) E), h, map_zero]
  set m := ((n : ZMod p)⁻¹).val
  have hm : (n : E) * (m : E) = 1 := by
    have e : ((n : ZMod p) * ((n : ZMod p)⁻¹)) = 1 := mul_inv_cancel₀ hz
    have := congrArg (ZMod.castHom (dvd_refl p) E) e
    rw [map_mul, map_one, map_natCast] at this
    have hm' : ((m : ℕ) : E) = ZMod.castHom (dvd_refl p) E ((n : ZMod p)⁻¹) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hm', this]
  have h1 := norm_natCast_le (E := E) n
  have h2 := norm_natCast_le (E := E) m
  have h3 : ‖(n : E)‖ * ‖(m : E)‖ = 1 := by rw [← norm_mul, hm, norm_one]
  nlinarith [norm_nonneg (n : E), norm_nonneg (m : E)]

noncomputable def orderAtPrime (τ : E →+* E) (π : E) (hπ : π ≠ 0) (hτπ : τ π = π)
    (hpow : ∀ x, τ^[p] x = x) : PrimeOrderData E p where
  T := τ
  π := π
  D := fun x => (τ x - x) / π
  hT := fun x => by field_simp; ring
  hπ := fun x hx => by rcases mul_eq_zero.1 hx with h | h; exacts [absurd h hπ, h]
  Dπ := by simp [hτπ]
  hp := hpow

section
variable {τ : E →+* E} {π : E} {hπ : π ≠ 0} {hτπ : τ π = π} {hpow : ∀ x, τ^[p] x = x}

lemma order_D (x : E) : (orderAtPrime τ π hπ hτπ hpow).D x = (τ x - x) / π := rfl

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Displacement
