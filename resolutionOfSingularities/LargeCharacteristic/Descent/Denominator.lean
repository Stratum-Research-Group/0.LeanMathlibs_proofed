import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

section Den

variable {N : ℕ} (g : Gauge N)

open Classical in

def den (v : ENNReal) : ℕ :=
  if h : ∃ (e : ℕ) (r : Fin e → ℚ), e ≤ N ∧ (∀ j, 0 ≤ r j) ∧
      ENNReal.ofReal (g.psi fun j => (r j : ℝ)) = v then
    Finset.univ.lcm fun j => (h.choose_spec.choose j).den
  else 1

theorem den_pos (v : ENNReal) : 0 < den g v := by
  unfold den
  split
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact Rat.den_nz _ hj
  · exact zero_lt_one

theorem den_mul_eq_int {e : ℕ} (he : e ≤ N) (w : Fin e → ℚ) (hw : ∀ j, 0 ≤ w j) {v : ENNReal}
    (hv : ENNReal.ofReal (g.psi fun j => (w j : ℝ)) = v) (j : Fin e) :
    ∃ z : ℤ, (den g v : ℚ) * w j = z := by
  classical
  have h : ∃ (e' : ℕ) (r : Fin e' → ℚ), e' ≤ N ∧ (∀ j, 0 ≤ r j) ∧
      ENNReal.ofReal (g.psi fun j => (r j : ℝ)) = v := ⟨e, w, he, hw, hv⟩
  rcases (hw j).lt_or_eq with hpos | hzero
  · obtain ⟨he', hr0, hrv⟩ := h.choose_spec.choose_spec
    have hw' : ∀ s, (0 : ℝ) ≤ (w s : ℝ) := fun s => by exact_mod_cast hw s
    have hr' : ∀ t, (0 : ℝ) ≤ (h.choose_spec.choose t : ℝ) := fun t => by exact_mod_cast hr0 t
    have hψ : g.psi (fun j => (w j : ℝ)) = g.psi (fun t => (h.choose_spec.choose t : ℝ)) :=
      (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg hw') (g.psi_nonneg hr')).mp (hv.trans hrv.symm)
    obtain ⟨E, hE⟩ := g.psi_eq_psi_of_rational hw' hr' (fun s => ⟨w s, rfl⟩)
      (fun t => ⟨h.choose_spec.choose t, rfl⟩) (by simpa using he) (by simpa using he') hψ
    have hj : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast hpos
    set t := (E ⟨j, hj⟩).1 with ht
    have hwt : ((h.choose_spec.choose t : ℚ) : ℝ) = (w j : ℝ) := hE ⟨j, hj⟩
    have hwt' : h.choose_spec.choose t = w j := by exact_mod_cast hwt
    have hden : (w j).den ∣ den g v := by
      unfold den
      rw [dif_pos h, ← hwt']
      exact Finset.dvd_lcm (Finset.mem_univ t)
    obtain ⟨m, hm⟩ := hden
    refine ⟨m * (w j).num, ?_⟩
    rw [hm]
    push_cast
    rw [mul_comm ((w j).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((w j).den : ℚ), Rat.mul_den_eq_num]
  · exact ⟨0, by rw [← hzero]; simp⟩

end Den

variable {k : Type u} [Field k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem den_spec_of_psi_eq (g : Gauge (d + 2)) (hO : EFTLocal k d O) {m e f : ℕ}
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

end LargeCharacteristic

end
