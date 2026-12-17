import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
open Matrix

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure IsModuleNorm (N : (Fin j → P) → ℝ) : Prop where
  add : ∀ x y, N (x + y) ≤ max (N x) (N y)
  smul : ∀ (a : P) x, N (a • x) = ‖a‖ * N x
  pos : ∀ x, x ≠ 0 → 0 < N x

def orthonormalBasis (N : (Fin j → P) → ℝ) {k : ℕ} (ω : Fin k → Fin j → P) : Prop :=
  ∀ c : Fin k → P, N (∑ i, c i • ω i) = ‖c‖

variable {N : (Fin j → P) → ℝ}

lemma IsModuleNorm.zero (hN : IsModuleNorm N) : N 0 = 0 := by
  have h := hN.smul 0 0
  rwa [zero_smul, norm_zero, zero_mul] at h

lemma IsModuleNorm.neg (hN : IsModuleNorm N) (x : Fin j → P) : N (-x) = N x := by
  have h := hN.smul (-1) x
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at h

lemma IsModuleNorm.nonneg (hN : IsModuleNorm N) (x : Fin j → P) : 0 ≤ N x := by
  by_cases hx : x = 0
  · rw [hx, hN.zero]
  · exact (hN.pos x hx).le

lemma IsModuleNorm.sub (hN : IsModuleNorm N) (x y : Fin j → P) : N (x - y) ≤ max (N x) (N y) := by
  rw [sub_eq_add_neg, ← hN.neg y]
  exact hN.add _ _

lemma sum_sub_sum {k : ℕ} (ω : Fin k → Fin j → P) (c c' : Fin k → P) :
    ∑ i, (c i - c' i) • ω i = ∑ i, c i • ω i - ∑ i, c' i • ω i := by
  rw [← Finset.sum_sub_distrib]
  simp only [sub_smul]

lemma orthonormal_sub (hN : IsModuleNorm N) {k : ℕ} {ω : Fin k → Fin j → P} (hω : orthonormalBasis N ω) (v : Fin j → P)
    (c c' : Fin k → P) : ‖c - c'‖ ≤ max (N (v - ∑ i, c i • ω i)) (N (v - ∑ i, c' i • ω i)) := by
  have h := hω (c' - c)
  have e : ∑ i, (c' - c) i • ω i = (v - ∑ i, c i • ω i) - (v - ∑ i, c' i • ω i) := by
    simp only [Pi.sub_apply]
    rw [sum_sub_sum]
    abel
  rw [e, ← norm_neg, neg_sub] at h
  rw [← h]
  exact hN.sub _ _

lemma exists_norm_sub_minimal (hN : IsModuleNorm N) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) {k : ℕ} {ω : Fin k → Fin j → P}
    (hω : orthonormalBasis N ω) (v : Fin j → P) :
    ∃ c₀ : Fin k → P, ∀ c : Fin k → P, N (v - ∑ i, c₀ i • ω i) ≤ N (v - ∑ i, c i • ω i) := by
  set ρ : (Fin k → P) → ℝ := fun c => N (v - ∑ i, c i • ω i) with hρ
  have hz : ∀ i : Fin k, ∃ z : P, ∀ c : Fin k → P, ‖z - c i‖ ≤ ρ c := by
    intro i
    obtain ⟨z, hz⟩ := hsph (Set.range fun c : Fin k → P => (c i, ρ c)) ⟨_, 0, rfl⟩ (by
      rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
      have h1 : ‖c i - c' i‖ ≤ max (ρ c) (ρ c') :=
        (norm_le_pi_norm (c - c') i).trans (orthonormal_sub hN hω v c c')
      rcases le_total (ρ c) (ρ c') with h | h
      · refine ⟨c i, Metric.mem_closedBall_self (hN.nonneg _), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact h1.trans (max_le h le_rfl)
      · refine ⟨c' i, ?_, Metric.mem_closedBall_self (hN.nonneg _)⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
        exact h1.trans (max_le le_rfl h))
    refine ⟨z, fun c => ?_⟩
    have h := Set.mem_iInter₂.1 hz (c i, ρ c) ⟨c, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at h
  choose z hz using hz
  refine ⟨z, fun c => ?_⟩
  have h1 : ‖z - c‖ ≤ ρ c := (pi_norm_le_iff_of_nonneg (hN.nonneg _)).2 fun i => hz i c
  have h3 : v - ∑ i, z i • ω i = (v - ∑ i, c i • ω i) - ∑ i, (z - c) i • ω i := by
    simp only [Pi.sub_apply]
    rw [sum_sub_sum]
    abel
  rw [h3]
  refine (hN.sub _ _).trans (max_le le_rfl ?_)
  rw [hω]
  exact h1

lemma norm_snoc_eq_max {k : ℕ} (c : Fin (k + 1) → P) :
    ‖c‖ = max ‖(Fin.init c : Fin k → P)‖ ‖c (Fin.last k)‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).2 fun i => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast i => exact (norm_le_pi_norm (Fin.init c) i).trans (le_max_left _ _)
  · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm c _)
      (norm_le_pi_norm c _)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField
