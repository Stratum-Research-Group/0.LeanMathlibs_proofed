import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry

open Matrix

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure IsUltrametricNorm (N : (Fin j → P) → ℝ) : Prop where
  add : ∀ x y, N (x + y) ≤ max (N x) (N y)
  smul : ∀ (a : P) x, N (a • x) = ‖a‖ * N x
  pos : ∀ x, x ≠ 0 → 0 < N x

def IsOrthonormal (N : (Fin j → P) → ℝ) {k : ℕ} (ω : Fin k → Fin j → P) : Prop :=
  ∀ c : Fin k → P, N (∑ i, c i • ω i) = ‖c‖

variable {N : (Fin j → P) → ℝ}

lemma IsUltrametricNorm.map_zero (hN : IsUltrametricNorm N) : N 0 = 0 := by
  have := hN.smul 0 0
  rwa [zero_smul, norm_zero, zero_mul] at this

lemma IsUltrametricNorm.map_neg (hN : IsUltrametricNorm N) (x : Fin j → P) : N (-x) = N x := by
  have := hN.smul (-1) x
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this

lemma IsUltrametricNorm.nonneg (hN : IsUltrametricNorm N) (x : Fin j → P) : 0 ≤ N x := by
  by_cases hx : x = 0
  · rw [hx, hN.map_zero]
  · exact (hN.pos x hx).le

lemma IsUltrametricNorm.map_sub_le_max (hN : IsUltrametricNorm N) (x y : Fin j → P) : N (x - y) ≤ max (N x) (N y) := by
  rw [sub_eq_add_neg, ← hN.map_neg y]; exact hN.add _ _

lemma sum_sub_smul_eq_sum_sub_sum {k : ℕ} (ω : Fin k → Fin j → P) (c c' : Fin k → P) :
    ∑ i, (c i - c' i) • ω i = ∑ i, c i • ω i - ∑ i, c' i • ω i := by
  rw [← Finset.sum_sub_distrib]; simp only [sub_smul]

lemma norm_sub_le_max_of_isOrthonormal (hN : IsUltrametricNorm N) {k : ℕ} {ω : Fin k → Fin j → P} (hω : IsOrthonormal N ω) (v : Fin j → P)
    (c c' : Fin k → P) : ‖c - c'‖ ≤ max (N (v - ∑ i, c i • ω i)) (N (v - ∑ i, c' i • ω i)) := by
  have h := hω (c' - c)
  have e : ∑ i, (c' - c) i • ω i = (v - ∑ i, c i • ω i) - (v - ∑ i, c' i • ω i) := by
    simp only [Pi.sub_apply]; rw [sum_sub_smul_eq_sum_sub_sum]; abel
  rw [e, ← norm_neg, neg_sub] at h
  rw [← h]; exact hN.map_sub_le_max _ _

lemma exists_best_approximation_of_isOrthonormal (hN : IsUltrametricNorm N) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {k : ℕ} {ω : Fin k → Fin j → P}
    (hω : IsOrthonormal N ω) (v : Fin j → P) :
    ∃ c₀ : Fin k → P, ∀ c : Fin k → P, N (v - ∑ i, c₀ i • ω i) ≤ N (v - ∑ i, c i • ω i) := by
  set ρ : (Fin k → P) → ℝ := fun c => N (v - ∑ i, c i • ω i) with hρ
  have hz : ∀ i : Fin k, ∃ z : P, ∀ c : Fin k → P, ‖z - c i‖ ≤ ρ c := by
    intro i
    obtain ⟨z, hz⟩ := hsph (Set.range fun c : Fin k → P => (c i, ρ c)) ⟨_, 0, rfl⟩ (by
      rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
      have h1 : ‖c i - c' i‖ ≤ max (ρ c) (ρ c') :=
        (norm_le_pi_norm (c - c') i).trans (norm_sub_le_max_of_isOrthonormal hN hω v c c')
      rcases le_total (ρ c) (ρ c') with h | h
      · refine ⟨c i, Metric.mem_closedBall_self (hN.nonneg _), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]; exact h1.trans (max_le h le_rfl)
      · refine ⟨c' i, ?_, Metric.mem_closedBall_self (hN.nonneg _)⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
        exact h1.trans (max_le le_rfl h))
    refine ⟨z, fun c => ?_⟩
    have := Set.mem_iInter₂.1 hz (c i, ρ c) ⟨c, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  choose z hz using hz
  refine ⟨z, fun c => ?_⟩
  have h1 : ‖z - c‖ ≤ ρ c := (pi_norm_le_iff_of_nonneg (hN.nonneg _)).2 fun i => hz i c
  have h3 : v - ∑ i, z i • ω i = (v - ∑ i, c i • ω i) - ∑ i, (z - c) i • ω i := by
    simp only [Pi.sub_apply]; rw [sum_sub_smul_eq_sum_sub_sum]; abel
  rw [h3]
  refine (hN.map_sub_le_max _ _).trans (max_le le_rfl ?_)
  rw [hω]; exact h1

lemma norm_eq_max_norm_init_norm_last {k : ℕ} (c : Fin (k + 1) → P) :
    ‖c‖ = max ‖(Fin.init c : Fin k → P)‖ ‖c (Fin.last k)‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).2 fun i => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast i => exact (norm_le_pi_norm (Fin.init c) i).trans (le_max_left _ _)
  · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm c _)
      (norm_le_pi_norm c _)

end Desingularization.Ultralimits.UltralimitNorm
