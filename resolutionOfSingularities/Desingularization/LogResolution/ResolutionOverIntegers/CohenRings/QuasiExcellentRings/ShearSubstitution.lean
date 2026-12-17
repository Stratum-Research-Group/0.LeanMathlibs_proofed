import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete

open MvPowerSeries IsLocalRing

theorem exists_weights_unique_min_weightedSum : ∀ (k : ℕ) (S : Set (Fin k → ℕ)), S.Nonempty →
    ∃ α ∈ S, ∃ w : Fin k → ℕ, (∀ i, 1 ≤ w i) ∧ (∀ i : Fin k, (i : ℕ) = 0 → w i = 1) ∧
      ∀ d ∈ S, d ≠ α → ∑ i, w i * α i < ∑ i, w i * d i := by
  intro k
  induction k with
  | zero =>
    intro S hS
    obtain ⟨α, hα⟩ := hS
    exact ⟨α, hα, fun _ => 1, fun _ => le_rfl, fun _ _ => rfl,
      fun d _ hd => absurd (Subsingleton.elim d α) hd⟩
  | succ k ih =>
    intro S hS
    obtain ⟨α', ⟨d₀, hd₀S, hd₀⟩, w', hw'1, -, hw'⟩ := ih (Fin.tail '' S) (hS.image _)
    have hU : ∃ j, ∃ d ∈ S, Fin.tail d = α' ∧ d 0 = j := ⟨d₀ 0, d₀, hd₀S, hd₀, rfl⟩
    classical
    obtain ⟨d₁, hd₁S, hd₁t, hd₁0⟩ := Nat.find_spec hU
    refine ⟨d₁, hd₁S, Fin.cons (1 : ℕ) (fun i => (Nat.find hU + 1) * w' i), ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cons_succ]
        have := hw'1 j
        exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    · intro i hi
      have : i = 0 := Fin.ext hi
      subst this; simp
    · intro d hdS hne
      have hsum : ∀ e : Fin (k+1) → ℕ,
          ∑ i, (Fin.cons (1 : ℕ) (fun i => (Nat.find hU + 1) * w' i) : Fin (k+1) → ℕ) i * e i
            = e 0 + (Nat.find hU + 1) * ∑ i, w' i * Fin.tail e i := by
        intro e
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp [Fin.tail, mul_assoc]
      rw [hsum, hsum, hd₁t, hd₁0]
      by_cases ht : Fin.tail d = α'
      · have h0 : Nat.find hU ≤ d 0 := Nat.find_min' hU ⟨d, hdS, ht, rfl⟩
        have h0' : d 0 ≠ Nat.find hU := by
          intro h
          apply hne
          rw [← Fin.cons_self_tail d, ← Fin.cons_self_tail d₁, ht, hd₁t, h, hd₁0]
        rw [ht]; omega
      · have := hw' (Fin.tail d) ⟨d, hdS, rfl⟩ ht
        nlinarith

section

variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable def shearSubst (w : Fin (n+1) → ℕ) : Fin (n+1) → MvPowerSeries (Fin (n+1)) R :=
  fun i => if i = 0 then X 0 else X i + X 0 ^ w i

noncomputable def shearSubstInv (w : Fin (n+1) → ℕ) : Fin (n+1) → MvPowerSeries (Fin (n+1)) R :=
  fun i => if i = 0 then X 0 else X i - X 0 ^ w i

theorem hasSubst_shearSubst {w : Fin (n+1) → ℕ} (hw : ∀ i, 1 ≤ w i) : HasSubst (shearSubst (R := R) w) :=
  hasSubst_of_constantCoeff_zero (fun i => by
    have : w i ≠ 0 := by have := hw i; omega
    unfold shearSubst; split_ifs <;> simp [zero_pow this])

theorem hasSubst_shearSubstInv {w : Fin (n+1) → ℕ} (hw : ∀ i, 1 ≤ w i) : HasSubst (shearSubstInv (R := R) w) :=
  hasSubst_of_constantCoeff_zero (fun i => by
    have : w i ≠ 0 := by have := hw i; omega
    unfold shearSubstInv; split_ifs <;> simp [zero_pow this])

theorem subst_shearSubstInv_subst_shearSubst {w : Fin (n+1) → ℕ} (hw : ∀ i, 1 ≤ w i) (f : MvPowerSeries (Fin (n+1)) R) :
    subst (shearSubstInv (R := R) w) (subst (shearSubst (R := R) w) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_shearSubst hw) (hasSubst_shearSubstInv hw)]
  have : (fun s => subst (shearSubstInv (R := R) w) (shearSubst (R := R) w s)) = X := by
    funext s
    unfold shearSubst
    split_ifs with h
    · rw [subst_X (hasSubst_shearSubstInv hw)]; simp [shearSubstInv, h]
    · rw [subst_add (hasSubst_shearSubstInv hw), subst_pow (hasSubst_shearSubstInv hw), subst_X (hasSubst_shearSubstInv hw),
        subst_X (hasSubst_shearSubstInv hw)]
      simp [shearSubstInv, h]
  rw [this, subst_self]; rfl

theorem map_shearSubst {S : Type*} [CommRing S] (h : R →+* S) (w : Fin (n+1) → ℕ) :
    (fun i => (shearSubst (R := R) w i).map h) = shearSubst (R := S) w := by
  funext i; unfold shearSubst; split_ifs <;> simp

noncomputable def specializeToFirstVariable (K : Type*) [CommRing K] : Fin (n+1) → MvPowerSeries Unit K :=
  fun i => if i = 0 then X () else 0

theorem hasSubst_specializeToFirstVariable (K : Type*) [CommRing K] : HasSubst (specializeToFirstVariable (n := n) K) :=
  hasSubst_of_constantCoeff_zero (fun i => by unfold specializeToFirstVariable; split_ifs <;> simp)

theorem subst_specializeToFirstVariable_eq_zero {K : Type*} [CommRing K] (H : MvPowerSeries (Fin (n+1)) K)
    (hH : ∀ k, coeff (Finsupp.single 0 k) H = 0) : subst (specializeToFirstVariable K) H = 0 := by
  refine MvPowerSeries.ext (fun e => ?_)
  rw [coeff_subst (hasSubst_specializeToFirstVariable K), map_zero]
  refine (finsum_congr (fun d => ?_)).trans finsum_zero
  by_cases hd : ∀ i, i ≠ 0 → d i = 0
  · have : d = Finsupp.single 0 (d 0) := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Finsupp.single_apply, hi, Ne.symm hi, hd i hi]
    rw [this, hH, zero_smul]
  · push Not at hd
    obtain ⟨i, hi, hdi⟩ := hd
    have : d.prod (fun s e => specializeToFirstVariable (n := n) K s ^ e) = 0 := by
      rw [Finsupp.prod]
      apply Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hdi)
      simp [specializeToFirstVariable, hi, zero_pow hdi]
    rw [this, map_zero, smul_zero]

theorem subst_specializeToFirstVariable_shearSubst {K : Type*} [CommRing K] {w : Fin (n+1) → ℕ} (hw1 : w 0 = 1)
    (hw : ∀ i, 1 ≤ w i) (F : MvPowerSeries (Fin (n+1)) K) :
    subst (specializeToFirstVariable K) (subst (shearSubst (R := K) w) F) = subst (fun i => (X () : MvPowerSeries Unit K) ^ w i) F := by
  rw [subst_comp_subst_apply (hasSubst_shearSubst hw) (hasSubst_specializeToFirstVariable K)]
  congr 1
  funext i
  unfold shearSubst
  split_ifs with h
  · subst h; rw [subst_X (hasSubst_specializeToFirstVariable K), hw1, pow_one]; simp [specializeToFirstVariable]
  · rw [subst_add (hasSubst_specializeToFirstVariable K), subst_pow (hasSubst_specializeToFirstVariable K), subst_X (hasSubst_specializeToFirstVariable K),
      subst_X (hasSubst_specializeToFirstVariable K)]
    simp [specializeToFirstVariable, h]

theorem subst_X_pow_weights_ne_zero_of_unique_min {K : Type*} [CommRing K] (F : MvPowerSeries (Fin (n+1)) K)
    (w : Fin (n+1) → ℕ) (hw : ∀ i, 1 ≤ w i) (α : Fin (n+1) →₀ ℕ) (hα : coeff α F ≠ 0)
    (huniq : ∀ d, coeff d F ≠ 0 → d ≠ α → ∑ i, w i * α i < ∑ i, w i * d i) :
    subst (fun i => (X () : MvPowerSeries Unit K) ^ w i) F ≠ 0 := by
  have hs : HasSubst (fun i => (X () : MvPowerSeries Unit K) ^ w i) :=
    hasSubst_of_constantCoeff_zero (fun i => by
      have : w i ≠ 0 := by have := hw i; omega
      simp [zero_pow this])
  have hprod : ∀ d : Fin (n+1) →₀ ℕ, d.prod (fun s e => ((X () : MvPowerSeries Unit K) ^ w s) ^ e) =
      X () ^ (∑ i, w i * d i) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [← pow_mul]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  intro h0
  have h1 := congrArg (coeff (Finsupp.single () (∑ i, w i * α i))) h0
  rw [coeff_subst hs, map_zero, finsum_eq_single _ α] at h1
  · rw [hprod, coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one] at h1
    exact hα h1
  · intro d hd
    by_cases hF : coeff d F = 0
    · rw [hF, zero_smul]
    · rw [hprod, coeff_X_pow, if_neg, smul_zero]
      intro heq
      have := Finsupp.single_injective () heq
      have := huniq d hF hd
      omega

theorem exists_shearSubst_residue_coeff_ne_zero [IsLocalRing R] (f : MvPowerSeries (Fin (n+1)) R)
    (hf : f.map (residue R) ≠ 0) :
    ∃ w : Fin (n+1) → ℕ, (∀ i, 1 ≤ w i) ∧
      ∃ k, residue R (coeff (Finsupp.single 0 k) (subst (shearSubst (R := R) w) f)) ≠ 0 := by
  set F := f.map (residue R) with hFdef
  have hne : ({e | ∃ d : Fin (n+1) →₀ ℕ, coeff d F ≠ 0 ∧ ⇑d = e} : Set (Fin (n+1) → ℕ)).Nonempty := by
    by_contra h
    apply hf
    ext d
    rw [map_zero]
    by_contra hd
    exact h ⟨d, d, hd, rfl⟩
  obtain ⟨α0, ⟨α, hα, rfl⟩, w, hw1, hw0, huniq⟩ := exists_weights_unique_min_weightedSum (n+1) _ hne
  refine ⟨w, hw1, ?_⟩
  by_contra hall
  push Not at hall
  have hH : ∀ k, coeff (Finsupp.single 0 k) ((subst (shearSubst w) f).map (residue R)) = 0 := by
    intro k; rw [coeff_map]; exact hall k
  have h0 := subst_specializeToFirstVariable_eq_zero _ hH
  rw [map_subst (hasSubst_shearSubst hw1), map_shearSubst, ← hFdef, subst_specializeToFirstVariable_shearSubst (hw0 0 rfl) hw1] at h0
  refine subst_X_pow_weights_ne_zero_of_unique_min F w hw1 α hα (fun d hd hdα => ?_) h0
  exact huniq _ ⟨d, hd, rfl⟩ (fun h => hdα (DFunLike.coe_injective h))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete
