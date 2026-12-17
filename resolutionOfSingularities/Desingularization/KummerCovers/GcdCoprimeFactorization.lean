import Mathlib

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem exists_gcd_split {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ (d : ℕ) (a' : Fin r → ℕ), 0 < d ∧ (∀ i, a i = d * a' i) ∧ ∃ c : Fin r → ℤ, ∑ i, c i * (a' i : ℤ) = 1 := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range fun i => (a i : ℤ))
  obtain ⟨δ, hδ⟩ := (Submodule.IsPrincipal.principal I)
  have hδI : δ ∈ I := by rw [hδ]; exact Ideal.mem_span_singleton_self δ
  have hdvd : ∀ i, δ ∣ (a i : ℤ) := fun i => by
    have : (a i : ℤ) ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hδ] at this
    exact Ideal.mem_span_singleton.1 this
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    have := hdvd ⟨0, hr⟩
    rw [zero_dvd_iff] at this
    have := ha ⟨0, hr⟩
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hδI
  refine ⟨δ.natAbs, fun i => (a i / δ.natAbs), Int.natAbs_pos.2 hδ0, fun i => ?_, ?_⟩
  · have : δ.natAbs ∣ a i := Int.natAbs_dvd_natAbs.2 (hdvd i) |>.trans (by simp)
    exact (Nat.mul_div_cancel' this).symm
  · refine ⟨fun i => c i * δ.sign, ?_⟩
    have key : ∀ i, (a i : ℤ) = δ * ((a i / δ.natAbs : ℕ) : ℤ) * δ.sign := by
      intro i
      have h1 : δ.natAbs ∣ a i := Int.natAbs_dvd_natAbs.2 (hdvd i) |>.trans (by simp)
      obtain ⟨k, hk⟩ := h1
      rw [hk, Nat.mul_div_cancel_left _ (Int.natAbs_pos.2 hδ0)]
      push_cast
      rw [show |δ| = δ * δ.sign by rw [Int.mul_sign_self, Int.natCast_natAbs]]
      ring
    have : δ * ∑ i, c i * δ.sign * ((a i / δ.natAbs : ℕ) : ℤ) = δ * 1 := by
      rw [mul_one, Finset.mul_sum]
      conv_rhs => rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, key i]; ring
    exact mul_left_cancel₀ hδ0 this

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
