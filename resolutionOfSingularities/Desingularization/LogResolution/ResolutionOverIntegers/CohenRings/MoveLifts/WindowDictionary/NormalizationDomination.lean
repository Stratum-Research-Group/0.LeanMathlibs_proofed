import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_isIntegral_pow_mul {B1 B2 : Subalgebra k K} {u : K} (hu : u ∈ B1) (hD : ∀ c ∈ B2, ∃ n : ℕ, u ^ n * c ∈ B1) {x : K}
    (hx : IsIntegral B2 x) : ∃ N : ℕ, IsIntegral B1 (u ^ N * x) := by
  classical
  obtain ⟨p, hpm, hpx⟩ := hx
  choose g hg using fun i => hD _ (p.coeff i).2
  set d := p.natDegree with hd
  set N := ∑ i ∈ Finset.range (d + 1), g i with hN
  refine ⟨N, ?_⟩
  set p' := p.map (algebraMap B2 K) with hp'
  have hp'm : p'.Monic := hpm.map _
  have hdeg : p'.natDegree = d := hpm.natDegree_map _
  set q := p'.scaleRoots (u ^ N) with hq
  have hqe : q.eval (u ^ N * x) = 0 := by
    have h := scaleRoots_eval₂_mul (p := p') (RingHom.id K) x (u ^ N)
    simp only [RingHom.id_apply] at h
    rw [← eval₂_id, h, eval₂_id, hp', eval_map, hpx, mul_zero]
  have hlift : q ∈ lifts (algebraMap B1 K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [hq, coeff_scaleRoots, hdeg, hp', coeff_map]
    by_cases hn : n < d
    · have hgn : g n ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      have hle : g n ≤ N * (d - n) := hgn.trans (Nat.le_mul_of_pos_right _ (by omega))
      have e : (algebraMap B2 K (p.coeff n)) * (u ^ N) ^ (d - n) =
          u ^ (N * (d - n) - g n) * (u ^ g n * (p.coeff n : K)) := by
        rw [← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm]; rfl
      rw [e]
      exact ⟨⟨_, B1.mul_mem (pow_mem hu _) (hg n)⟩, rfl⟩
    · rcases Nat.lt_or_ge d n with h | h
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero, zero_mul]; exact ⟨0, map_zero _⟩
      · have : n = d := by omega
        subst this
        have hc : p.coeff d = 1 := hpm.coeff_natDegree
        rw [hc, map_one, Nat.sub_self, pow_zero, mul_one]; exact ⟨1, map_one _⟩
  obtain ⟨q0, hmap, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 hp'm)
  exact ⟨q0, hmon, by rw [eval₂_eq_eval_map, hmap, hqe]⟩

theorem inv_mem_of_dominates {O R : Subalgebra k K} (hd : Dominates O R) {x : K} (hx : x ∈ R) (hx0 : x ≠ 0)
    (hxi : x⁻¹ ∈ O) : x⁻¹ ∈ R := by
  by_contra hn
  have h1 : x ∈ nonUnitsIn R := ⟨hx, fun h => hn h.2.2⟩
  exact (hd.2 h1).2 ⟨hd.1 hx, hx0, hxi⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_normalize (B : Subalgebra k K) : B ≤ normalization B := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm
