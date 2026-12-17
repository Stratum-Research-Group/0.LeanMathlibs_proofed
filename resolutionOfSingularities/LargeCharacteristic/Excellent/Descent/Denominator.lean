import LargeCharacteristic.Descent.Denominator
import LargeCharacteristic.Excellent.Defs

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

variable {k : Type u} [Field k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem den_spec_of_psi_eq (g : Gauge (d + 2)) (hO : ExcLocal k d O) {m e f : ℕ}
    (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w)
    (hpsi : ENNReal.ofReal (g.psi fun j => (w j : ℝ)) = inv g O) (j : Fin e) :
    ∃ z : ℤ, (den g (inv g O) : ℚ) * w j = z := by
  obtain ⟨hw, -, -, hdim, -⟩ := hL
  have h2 := hO.dim_le
  rw [hdim] at h2
  have hef : e + f ≤ d + 1 := by exact_mod_cast h2
  exact den_mul_eq_int g (by omega) w (fun j => (hw j).1.le) hpsi j

end Descent

end LargeCharacteristic.Excellent

end
