import LargeCharacteristic.LocalInvariant.ImprovementRank

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped TensorProduct

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

private theorem improvement_sup_pow_le {R : Type*} [CommRing R] (A B T : Ideal R) (n : ℕ)
    (h : ∀ i ≤ n, A ^ i * B ^ (n - i) ≤ T) : (A ⊔ B) ^ n ≤ T := by
  rw [← Submodule.add_eq_sup, add_pow]
  refine Finset.sum_induction _ (· ≤ T) (fun a b ha hb => ?_)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun i hi => ?_
  · rw [Submodule.add_eq_sup]
    exact sup_le ha hb
  · exact Ideal.mul_le_left.trans (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem improvement_step {R : Type*} [CommRing R] {I J A B : Ideal R} {N ρ : ℕ}
    (hρ : 1 ≤ ρ) (hA : A ≤ I) (hB : B ≤ I) (hAN : A ^ (N + 1) ≤ J * I ^ N)
    (hBρ : B ^ ρ ≤ J * I ^ (ρ - 1)) : (A ⊔ B) ^ (N + ρ) ≤ J * I ^ (N + ρ - 1) := by
  refine improvement_sup_pow_le A B _ (N + ρ) fun i hi => ?_
  by_cases hiN : N + 1 ≤ i
  · have e1 : A ^ i = A ^ (N + 1) * A ^ (i - (N + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    calc A ^ i * B ^ (N + ρ - i) = A ^ (N + 1) * (A ^ (i - (N + 1)) * B ^ (N + ρ - i)) := by
          rw [e1, mul_assoc]
      _ ≤ (J * I ^ N) * (I ^ (i - (N + 1)) * I ^ (N + ρ - i)) :=
          Ideal.mul_mono hAN (Ideal.mul_mono (Ideal.pow_right_mono hA _) (Ideal.pow_right_mono hB _))
      _ = J * I ^ (N + ρ - 1) := by
          rw [← pow_add, mul_assoc, ← pow_add]
          congr 2
          omega
  · have e2 : B ^ (N + ρ - i) = B ^ ρ * B ^ (N - i) := by
      rw [← pow_add]
      congr 1
      omega
    calc A ^ i * B ^ (N + ρ - i) = B ^ ρ * (A ^ i * B ^ (N - i)) := by
          rw [e2]
          ring
      _ ≤ (J * I ^ (ρ - 1)) * (I ^ i * I ^ (N - i)) :=
          Ideal.mul_mono hBρ (Ideal.mul_mono (Ideal.pow_right_mono hA _) (Ideal.pow_right_mono hB _))
      _ = J * I ^ (N + ρ - 1) := by
          rw [← pow_add, mul_assoc, ← pow_add]
          congr 2
          omega

theorem exists_coeff_order_lt_of_not_isReductionProjection (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (hnot : ¬ IsReductionProjection D φ) :
    ∃ x ∈ maximalIdeal D, ∃ P : Polynomial (MvPowerSeries (Fin n) (ResidueField D)),
      P.Monic ∧ P.natDegree = projectionRank D φ ∧
      P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
        projectionCharpoly D φ x ∧
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ projectionRank D φ ∧
        seriesOrder (P.coeff (projectionRank D φ - l)) < (l : ℕ∞) := by
  classical
  by_contra hcon
  apply hnot
  have : IsNoetherianRing D := hD.isNoetherianRing
  have : IsLocalHom φ := hφ.isLocalHom
  set ρ := projectionRank D φ with hρdef
  set J := projectionIdeal D φ with hJdef
  have hJm : J ≤ maximalIdeal D := by
    rw [hJdef, projectionIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hX : (MvPowerSeries.X i : MvPowerSeries (Fin n) (ResidueField D)) ∈
        maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) :=
      seriesMaximalIdeal_eq (σ := Fin n) (k := ResidueField D) ▸ X_mem_seriesMaximalIdeal i
    exact map_nonunit φ _ hX
  have hmap : ∀ (l : ℕ) (a : MvPowerSeries (Fin n) (ResidueField D)),
      a ∈ seriesMaximalIdeal (Fin n) (ResidueField D) ^ l → φ a ∈ J ^ l := by
    intro l a ha
    have h1 : (seriesMaximalIdeal (Fin n) (ResidueField D) ^ l).map φ = J ^ l := by
      rw [Ideal.map_pow, seriesMaximalIdeal_eq, mvPowerSeries_maximalIdeal_eq, Ideal.map_span,
        hJdef, projectionIdeal, ← Set.range_comp]
      rfl
    rw [← h1]
    exact Ideal.mem_map_of_mem φ ha
  have key : ∀ x ∈ maximalIdeal D, x ^ ρ ∈ J * maximalIdeal D ^ (ρ - 1) ∧ 1 ≤ ρ := by
    intro x hx
    obtain ⟨f, hf⟩ := exists_isCharacteristicSystem hφ (fun _ : Unit => x)
    have hPm : (f.f ()).Monic := f.monic ()
    have hPd : (f.f ()).natDegree = ρ := (f.natDegree_eq ()).trans hf.deg_eq
    have hPχ := hf.map_eq ()
    have hρ1 : 1 ≤ ρ := by
      have h0 := f.deg_pos
      rw [hf.deg_eq] at h0
      exact h0
    have hcoef : ∀ i < ρ, (f.f ()).coeff i ∈ seriesMaximalIdeal (Fin n) (ResidueField D) ^ (ρ - i) := by
      intro i hi
      rw [← le_seriesOrder_iff_mem_pow]
      by_contra hlt
      refine hcon ⟨x, hx, f.f (), hPm, hPd, hPχ, ρ - i, by omega, by omega, ?_⟩
      rw [show ρ - (ρ - i) = i by omega]
      exact lt_of_not_ge hlt
    have hev : (f.f ()).eval₂ φ x = 0 := improvement_eval₂_eq_zero hD hφ hPχ
    rw [hPm.as_sum, hPd, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum] at hev
    have hsum : (∑ i ∈ Finset.range ρ,
        (Polynomial.C ((f.f ()).coeff i) * Polynomial.X ^ i).eval₂ φ x) ∈
          J * maximalIdeal D ^ (ρ - 1) := by
      refine Ideal.sum_mem _ fun i hi => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      have hi' : i < ρ := Finset.mem_range.mp hi
      have h1 : φ ((f.f ()).coeff i) ∈ J ^ (ρ - i) := hmap _ _ (hcoef i hi')
      have h2 : x ^ i ∈ maximalIdeal D ^ i := Ideal.pow_mem_pow hx i
      have h3 : J ^ (ρ - i) * maximalIdeal D ^ i ≤ J * maximalIdeal D ^ (ρ - 1) := by
        calc J ^ (ρ - i) * maximalIdeal D ^ i = J * J ^ (ρ - i - 1) * maximalIdeal D ^ i := by
              rw [← pow_succ']
              congr 2
              omega
          _ ≤ J * maximalIdeal D ^ (ρ - i - 1) * maximalIdeal D ^ i :=
              Ideal.mul_mono_left (Ideal.mul_mono_right (Ideal.pow_right_mono hJm _))
          _ = J * maximalIdeal D ^ (ρ - 1) := by
              rw [mul_assoc, ← pow_add]
              congr 2
              omega
      exact h3 (Ideal.mul_mem_mul h1 h2)
    refine ⟨?_, hρ1⟩
    rw [eq_neg_of_add_eq_zero_left hev]
    exact (Ideal.neg_mem_iff _).mpr hsum
  obtain ⟨-, hρ1⟩ := key 0 (Ideal.zero_mem _)
  have hind : ∀ T : Finset D, (↑T : Set D) ⊆ maximalIdeal D →
      ∃ N, (J ⊔ Ideal.span ↑T) ^ (N + 1) ≤ J * maximalIdeal D ^ N := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a T ha ih =>
      intro hT
      rw [Finset.coe_insert, Set.insert_subset_iff] at hT
      obtain ⟨N, hN⟩ := ih hT.2
      refine ⟨N + ρ - 1, ?_⟩
      have hA : J ⊔ Ideal.span ↑T ≤ maximalIdeal D := sup_le hJm (Ideal.span_le.mpr hT.2)
      have hB : Ideal.span {a} ≤ maximalIdeal D := (Ideal.span_singleton_le_iff_mem _).mpr hT.1
      have hBρ : Ideal.span {a} ^ ρ ≤ J * maximalIdeal D ^ (ρ - 1) := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
        exact (key a hT.1).1
      have hstep := improvement_step hρ1 hA hB hN hBρ
      rw [show N + ρ - 1 + 1 = N + ρ by omega, Finset.coe_insert, Ideal.span_insert]
      calc (J ⊔ (Ideal.span {a} ⊔ Ideal.span ↑T)) ^ (N + ρ) =
            ((J ⊔ Ideal.span ↑T) ⊔ Ideal.span {a}) ^ (N + ρ) := by
            rw [sup_comm (Ideal.span {a}), sup_assoc]
        _ ≤ J * maximalIdeal D ^ (N + ρ - 1) := hstep
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (maximalIdeal D) : (maximalIdeal D).FG)
  obtain ⟨N, hN⟩ := hind S fun s hs => by
    rw [SetLike.mem_coe, ← (hS : Ideal.span (↑S : Set D) = maximalIdeal D)]
    exact Ideal.subset_span hs
  have hS' : Ideal.span (↑S : Set D) = maximalIdeal D := hS
  have hJS : J ⊔ Ideal.span ↑S = maximalIdeal D := by
    rw [hS']
    exact sup_eq_right.mpr hJm
  refine ⟨hφ, N, le_antisymm ?_ ?_⟩
  · calc maximalIdeal D ^ (N + 1) = (J ⊔ Ideal.span ↑S) ^ (N + 1) := by rw [hJS]
      _ ≤ J * maximalIdeal D ^ N := hN
  · calc J * maximalIdeal D ^ N ≤ maximalIdeal D * maximalIdeal D ^ N := Ideal.mul_mono_left hJm
      _ = maximalIdeal D ^ (N + 1) := (pow_succ' _ N).symm

theorem exists_projectionRank_lt_of_coeff_order_lt (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    (hx : x ∈ maximalIdeal D) {P : Polynomial (MvPowerSeries (Fin n) (ResidueField D))}
    (hPm : P.Monic) (hPd : P.natDegree = projectionRank D φ)
    (hPχ : P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
      projectionCharpoly D φ x)
    {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ projectionRank D φ)
    (hord : seriesOrder (P.coeff (projectionRank D φ - l)) < (l : ℕ∞)) :
    ∃ φ' : MvPowerSeries (Fin n) (ResidueField D) →+* D,
      IsProjection D φ' ∧ projectionRank D φ' < projectionRank D φ := by
  classical
  have : Infinite (ResidueField D) := hD.infinite_residueField
  have hlt : ((improvementLastEquiv (ResidueField D) n).symm
      (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))).order <
        (projectionRank D φ : ℕ∞) := improvement_order_lt hPd hl1 hl hord
  have hne : (improvementLastEquiv (ResidueField D) n).symm
      (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))) ≠ 0 := by
    intro h0
    rw [h0, MvPowerSeries.order_zero] at hlt
    exact absurd hlt (not_lt.mpr le_top)
  obtain ⟨c, hc⟩ := powerSeries_exists_subst_linear_ne_zero
    {(improvementLastEquiv (ResidueField D) n).symm
      (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))}
    fun g hg => by rw [Finset.mem_singleton.mp hg]; exact hne
  obtain ⟨d, hdo, hlow, hd⟩ := hc _ (Finset.mem_singleton_self _)
  have hdρ : d < projectionRank D φ := by
    have h1 : (d : ℕ∞) < (projectionRank D φ : ℕ∞) := by rw [hdo]; exact hlt
    exact_mod_cast h1
  have hPx : P.eval₂ φ x = 0 := improvement_eval₂_eq_zero hD hφ hPχ
  have hxd := improvement_pow_mem_span hD hφ hx hPx c hlow hd
  exact ⟨_, improvement_isProjection hD hφ hx (c ∘ Fin.castSucc) hxd,
    lt_of_le_of_lt (improvementRank_projectionRank_le hD hφ hx hPm hPd hPχ c hlow hd) hdρ⟩

end LocalInvariant

end LargeCharacteristic

end
