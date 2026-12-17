import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Polynomial

theorem mem_of_isSeparable_of_pow_mem {R : Type u} [Field R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    (kF : Subfield R) (α : R) (G : R[X]) (hG : ∀ i, G.coeff i ∈ kF) (h0 : G.eval α = 0)
    (h1 : (derivative G).eval α ≠ 0) (e : ℕ) (he : α ^ p ^ e ∈ kF) : α ∈ kF := by
  have : ExpChar R p := ExpChar.prime hp.out
  have : ExpChar kF p := (algebraMap kF R).expChar (algebraMap kF R).injective p
  obtain ⟨G₀, hG₀⟩ : G ∈ lifts (algebraMap kF R) :=
    (lifts_iff_coeff_lifts G).2 fun i => ⟨⟨_, hG i⟩, rfl⟩
  have hpow : ∃ n : ℕ, α ^ p ^ n ∈ (algebraMap kF R).range := ⟨e, ⟨⟨_, he⟩, rfl⟩⟩
  have hsep := (minpoly.natSepDegree_eq_one_iff_pow_mem p).2 hpow
  obtain ⟨n, hn⟩ := (minpoly.natSepDegree_eq_one_iff_eq_X_sub_C_pow p).1 hsep
  have hG0 : aeval α G₀ = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    have : G₀.map (algebraMap kF R) = G := hG₀
    rw [this, h0]
  have hdvd : (X - C α) ^ p ^ n ∣ G := by
    rw [← hn]
    have := Polynomial.map_dvd (algebraMap kF R) (minpoly.dvd kF α hG0)
    have h2 : G₀.map (algebraMap kF R) = G := hG₀
    rwa [h2] at this
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    rw [pow_zero, pow_one] at hn
    have hc := congrArg (fun f => f.coeff 0) hn
    simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hc
    have : α = -(algebraMap kF R ((minpoly kF α).coeff 0)) := by rw [hc, neg_neg]
    rw [this]
    exact kF.neg_mem (SetLike.coe_mem _)
  · exfalso
    have h2 : (X - C α) ^ 2 ∣ G := by
      refine dvd_trans (pow_dvd_pow _ ?_) hdvd
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn0
    obtain ⟨H, rfl⟩ := h2
    apply h1
    simp [derivative_mul, derivative_pow]
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
