import Desingularization.SemistableReduction.ImmediateRadicialExtensions.KrasnerLemma
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

theorem le_of_forall_mul_le_mul_shift (n f c e : ℕ) (N : ℕ → ℕ) (h0 : 1 ≤ N 0) (hN : ∀ m, N m ≤ (m + 1) ^ e)
    (h : ∀ m, n * N m ≤ f * N (m + c)) : n ≤ f := by
  by_contra hlt
  push_neg at hlt
  have hk : ∀ k, n ^ k ≤ f ^ k * N (k * c) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      calc n ^ (k + 1) = n * n ^ k := pow_succ' _ _
        _ ≤ n * (f ^ k * N (k * c)) := Nat.mul_le_mul_left _ ih
        _ = f ^ k * (n * N (k * c)) := by ring
        _ ≤ f ^ k * (f * N (k * c + c)) := Nat.mul_le_mul_left _ (h _)
        _ = f ^ (k + 1) * N ((k + 1) * c) := by rw [Nat.succ_mul]; ring
  have hk2 : ∀ k, (f + 1) ^ k ≤ f ^ k * ((k + 1) * (c + 1)) ^ e := by
    intro k
    refine (Nat.pow_le_pow_left hlt k).trans ((hk k).trans (Nat.mul_le_mul_left _ ((hN _).trans
      (Nat.pow_le_pow_left ?_ e))))
    nlinarith
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · have := hk2 1; simp at this
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  set r : ℝ := (f + 1) / f with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hfR]; linarith
  have ht := tendsto_pow_const_div_const_pow_of_one_lt e hr1
  set ε : ℝ := 1 / (2 * (c + 1)) ^ e
  have hε : 0 < ε := by positivity
  obtain ⟨k, hk3, hk1⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcast : ((f : ℝ) + 1) ^ k ≤ (f : ℝ) ^ k * (((k : ℝ) + 1) * ((c : ℝ) + 1)) ^ e := by
    exact_mod_cast hk2 k
  have hrk : r ^ k ≤ (((k : ℝ) + 1) * ((c : ℝ) + 1)) ^ e := by
    rw [hr, div_pow, div_le_iff₀ (pow_pos hfR k)]; linarith
  have hle : (((k : ℝ) + 1) * ((c : ℝ) + 1)) ^ e ≤ (2 * ((c : ℝ) + 1)) ^ e * (k : ℝ) ^ e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have hpos : 0 < r ^ k := pow_pos (by linarith) k
  have : ε ≤ (k : ℝ) ^ e / r ^ k := by
    rw [le_div_iff₀ hpos]
    have h2 : 0 < (2 * ((c : ℝ) + 1)) ^ e := by positivity
    calc ε * r ^ k ≤ ε * ((2 * ((c : ℝ) + 1)) ^ e * (k : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left (hrk.trans hle) hε.le
      _ = (k : ℝ) ^ e := by simp only [ε]; field_simp
  linarith

theorem le_card_of_linearIndependent_mul_mem_span {Λ : Type*} [Field Λ] (κ : Subfield Λ) {ι : Type*} [Fintype ι] (w : ι → Λ)
    (Δ : Λ) (hΔ : Δ ≠ 0) {D : ℕ} (y : Fin D → Λ) (hy : LinearIndependent κ y)
    (hmem : ∀ j, Δ * y j ∈ Submodule.span κ (Set.range w)) : D ≤ Fintype.card ι := by
  set V := Submodule.span κ (Set.range w)
  let z : Fin D → V := fun j => ⟨Δ * y j, hmem j⟩
  have hz : LinearIndependent κ z := by
    apply LinearIndependent.of_comp V.subtype
    have : V.subtype ∘ z = (LinearMap.mulLeft κ Δ) ∘ y := by funext j; rfl
    rw [this]
    exact hy.map' _ (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hΔ))
  haveI : Module.Finite κ V := FiniteDimensional.span_of_finite κ (Set.finite_range w)
  calc D = Fintype.card (Fin D) := (Fintype.card_fin D).symm
    _ ≤ Module.finrank κ V := hz.fintype_card_le_finrank
    _ ≤ Fintype.card ι := finrank_range_le_card w

noncomputable def exponentsTotalDegreeLE (e m : ℕ) : Finset (Fin e →₀ ℕ) :=
  ((Finset.univ : Finset (Fin e → Fin (m + 1))).image
    (fun g => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))).filter
    (fun I => (I.sum fun _ k => k) ≤ m)

theorem apply_le_sum {e : ℕ} (I : Fin e →₀ ℕ) (i : Fin e) : I i ≤ I.sum fun _ k => k := by
  classical
  by_cases hi : i ∈ I.support
  · exact Finset.single_le_sum (f := fun j => I j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _

theorem mem_exponentsTotalDegreeLE {e m : ℕ} {I : Fin e →₀ ℕ} : I ∈ exponentsTotalDegreeLE e m ↔ (I.sum fun _ k => k) ≤ m := by
  unfold exponentsTotalDegreeLE
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨I i, Nat.lt_succ_of_le
    ((apply_le_sum I i).trans h)⟩, Finset.mem_univ _, ?_⟩, h⟩⟩
  ext i; simp

theorem card_exponentsTotalDegreeLE_le (e m : ℕ) : (exponentsTotalDegreeLE e m).card ≤ (m + 1) ^ e := by
  unfold exponentsTotalDegreeLE
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem one_le_card_exponentsTotalDegreeLE_zero (e : ℕ) : 1 ≤ (exponentsTotalDegreeLE e 0).card :=
  Finset.card_pos.2 ⟨0, mem_exponentsTotalDegreeLE.2 (by simp)⟩

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
