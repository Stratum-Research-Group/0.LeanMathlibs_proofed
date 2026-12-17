import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
universe u

section
variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isUnit_one_add_X (i : ι) : IsUnit (1 + X i : MvPowerSeries ι k) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp

noncomputable def oneAddXUnit (i : ι) : (MvPowerSeries ι k)ˣ := (isUnit_one_add_X i).unit

theorem coe_oneAddXUnit (i : ι) : ((oneAddXUnit i : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k) = 1 + X i := rfl

noncomputable def prodOneAddXZpow (p : ι → ℤ) : (MvPowerSeries ι k)ˣ := ∏ i, oneAddXUnit i ^ p i

theorem prodOneAddXZpow_add (p q : ι → ℤ) : (prodOneAddXZpow (p + q) : (MvPowerSeries ι k)ˣ) = prodOneAddXZpow p * prodOneAddXZpow q := by
  simp only [prodOneAddXZpow, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem coe_prodOneAddXZpow_natCast (q : ι → ℕ) : ((prodOneAddXZpow (fun i => (q i : ℤ)) : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k) =
    ((∏ i, (1 + MvPolynomial.X i) ^ q i : MvPolynomial ι k) : MvPowerSeries ι k) := by
  have hX : ∀ i, MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X i : MvPolynomial ι k) = X i :=
    fun i => MvPolynomial.coe_X i
  rw [show ((∏ i, (1 + MvPolynomial.X i) ^ q i : MvPolynomial ι k) : MvPowerSeries ι k) =
      MvPolynomial.coeToMvPowerSeries.ringHom (∏ i, (1 + MvPolynomial.X i) ^ q i) from rfl, map_prod]
  simp only [prodOneAddXZpow, Units.coe_prod, zpow_natCast, Units.val_pow_eq_pow_val, coe_oneAddXUnit, map_pow, map_add, map_one, hX]

theorem eq_zero_of_sum_smul_prodOneAddXZpow_eq_zero (F : Finset (ι → ℤ)) (c : (ι → ℤ) → k)
    (h : ∑ p ∈ F, c p • ((prodOneAddXZpow p : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k) = 0) : ∀ p ∈ F, c p = 0 := by
  classical
  set s : ι → ℤ := fun i => ∑ p ∈ F, |p i| with hs
  have hpos : ∀ p ∈ F, ∀ i, 0 ≤ p i + s i := by
    intro p hp i
    have h1 : |p i| ≤ s i := Finset.single_le_sum (f := fun p : ι → ℤ => |p i|) (fun _ _ => abs_nonneg _) hp
    have h2 := neg_abs_le (p i)
    linarith
  set q : (ι → ℤ) → ι → ℕ := fun p i => (p i + s i).toNat with hq
  have hq' : ∀ p ∈ F, (fun i => ((q p i : ℕ) : ℤ)) = p + s := by
    intro p hp; funext i; simp only [hq, Pi.add_apply]; exact Int.toNat_of_nonneg (hpos p hp i)
  have h2 : ∑ p ∈ F, c p • ((prodOneAddXZpow (p + s) : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k) = 0 := by
    have := congrArg (· * ((prodOneAddXZpow s : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k)) h
    simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [prodOneAddXZpow_add, Units.val_mul]
  have h3 : ((∑ p ∈ F, c p • ∏ i, (1 + MvPolynomial.X i) ^ q p i : MvPolynomial ι k) : MvPowerSeries ι k) = 0 := by
    rw [← h2]
    rw [show ((∑ p ∈ F, c p • ∏ i, (1 + MvPolynomial.X i) ^ q p i : MvPolynomial ι k) : MvPowerSeries ι k) =
      MvPolynomial.coeToMvPowerSeries.ringHom (∑ p ∈ F, c p • ∏ i, (1 + MvPolynomial.X i) ^ q p i) from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hq' p hp, coe_prodOneAddXZpow_natCast, MvPolynomial.smul_eq_C_mul, map_mul, MvPowerSeries.smul_eq_C_mul]
    exact congrArg (· * _) (MvPolynomial.coe_C (c p))
  have h4 : (∑ p ∈ F, c p • ∏ i, (1 + MvPolynomial.X i) ^ q p i : MvPolynomial ι k) = 0 := by
    have := MvPolynomial.coe_injective (σ := ι) (R := k)
    exact this (by rw [h3]; rfl)
  have h5 := congrArg (MvPolynomial.aeval (fun i : ι => (MvPolynomial.X i - 1 : MvPolynomial ι k))) h4
  simp only [map_sum, map_smul, map_prod, map_pow, map_add, map_one, MvPolynomial.aeval_X, add_sub_cancel,
    map_zero] at h5
  intro p0 hp0
  have h6 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (q p0))) h5
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero_apply] at h6
  rw [Finset.sum_eq_single p0] at h6
  · have hm : (∏ i, (MvPolynomial.X i : MvPolynomial ι k) ^ q p0 i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (q p0)) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · simp
      · intro i; simp
    rw [MvPolynomial.coeff_smul, hm, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul, mul_one] at h6
    exact h6
  · intro p hp hne
    have hm : (∏ i, (MvPolynomial.X i : MvPolynomial ι k) ^ q p i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (q p)) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · simp
      · intro i; simp
    rw [MvPolynomial.coeff_smul, hm, MvPolynomial.coeff_monomial, if_neg, smul_zero]
    intro heq
    apply hne
    have : q p = q p0 := by
      have := congrArg (fun f : ι →₀ ℕ => (f : ι → ℕ)) heq
      simpa using this
    have e1 := hq' p hp
    have e2 := hq' p0 hp0
    rw [this, e2] at e1
    funext i
    have := congrFun e1 i
    simp only [Pi.add_apply] at this
    linarith
  · intro h; exact absurd hp0 h

end

section
variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_sum_coeff_prodOneAddXZpow_eq_ite (F : Finset (ι → ℤ)) (p0 : ι → ℤ) (hp0 : p0 ∈ F) :
    ∃ c : (ι →₀ ℕ) →₀ k, ∀ p ∈ F,
      (c.sum fun N a => a * coeff N ((prodOneAddXZpow p : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k)) =
        if p = p0 then 1 else 0 := by
  classical
  let v : (ι →₀ ℕ) → (F → k) := fun N p => coeff N ((prodOneAddXZpow (p : ι → ℤ) : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k)
  let x : F → k := fun p => if (p : ι → ℤ) = p0 then 1 else 0
  have hx : x ∈ Submodule.span k (Set.range v) := by
    by_contra hnot
    obtain ⟨f, hfx, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    let cc : (ι → ℤ) → k := fun p => if hp : p ∈ F then f (fun j => if (⟨p, hp⟩ : F) = j then 1 else 0) else 0
    have hf : ∀ w : F → k, f w = ∑ p : F, w p * cc p := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [cc, p.2, dif_pos, smul_eq_mul]
    have hz : ∑ p ∈ F, cc p • ((prodOneAddXZpow p : (MvPowerSeries ι k)ˣ) : MvPowerSeries ι k) = 0 := by
      ext N
      have h1 : f (v N) = 0 := hker (Submodule.subset_span ⟨N, rfl⟩)
      rw [hf] at h1
      rw [map_sum, map_zero, ← Finset.sum_coe_sort F]
      rw [← h1]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [LinearMap.map_smul_of_tower, smul_eq_mul, mul_comm]
    have h0 := eq_zero_of_sum_smul_prodOneAddXZpow_eq_zero F cc hz
    apply hfx
    rw [hf]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [h0 p p.2, mul_zero]
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  refine ⟨c, fun p hp => ?_⟩
  have := congrFun hc ⟨p, hp⟩
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simpa [x, v, Finsupp.sum] using this
end

section
variable {A : Type u} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem map_prodOneAddXZpow {A' : Type*} [CommRing A'] (f : A →+* A') (p : ι → ℤ) :
    Units.map (MvPowerSeries.map (σ := ι) f).toMonoidHom (prodOneAddXZpow p) = prodOneAddXZpow p := by
  rw [prodOneAddXZpow, prodOneAddXZpow, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow]
  congr 1
  apply Units.ext
  rw [Units.coe_map, coe_oneAddXUnit, coe_oneAddXUnit]
  show MvPowerSeries.map f (1 + X i) = 1 + X i
  rw [map_add, map_one, map_X]

theorem map_coeff_prodOneAddXZpow {A' : Type*} [CommRing A'] (f : A →+* A') (p : ι → ℤ) (N : ι →₀ ℕ) :
    f (coeff N ((prodOneAddXZpow p : (MvPowerSeries ι A)ˣ) : MvPowerSeries ι A)) =
      coeff N ((prodOneAddXZpow p : (MvPowerSeries ι A')ˣ) : MvPowerSeries ι A') := by
  rw [← map_prodOneAddXZpow f p, Units.coe_map]
  show _ = coeff N (MvPowerSeries.map f _)
  rw [coeff_map]

theorem exists_sum_coeff_prodOneAddXZpow_eq_ite_of_isLocalRing [IsLocalRing A] (F : Finset (ι → ℤ)) (p0 : ι → ℤ) (hp0 : p0 ∈ F) :
    ∃ c : (ι →₀ ℕ) →₀ A, ∀ p ∈ F,
      (c.sum fun N a => a * coeff N ((prodOneAddXZpow p : (MvPowerSeries ι A)ˣ) : MvPowerSeries ι A)) =
        if p = p0 then 1 else 0 := by
  classical
  let v : (ι →₀ ℕ) → (F → A) := fun N p => coeff N ((prodOneAddXZpow (p : ι → ℤ) : (MvPowerSeries ι A)ˣ) : MvPowerSeries ι A)
  have hsm : ∀ z : F → A, (∀ p, z p ∈ IsLocalRing.maximalIdeal A) →
      z ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (F → A)) := by
    intro z hz
    rw [pi_eq_sum_univ z]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem_smul (hz p) Submodule.mem_top
  have htop : (⊤ : Submodule A (F → A)) ≤ Submodule.span A (Set.range v) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
    obtain ⟨cb, hcb⟩ := exists_sum_coeff_prodOneAddXZpow_eq_ite (k := IsLocalRing.ResidueField A) F (q : ι → ℤ) q.2
    choose lift hlift using IsLocalRing.residue_surjective (R := A)
    set y : F → A := ∑ N ∈ cb.support, lift (cb N) • v N with hy
    have hyN : y ∈ Submodule.span A (Set.range v) :=
      Submodule.sum_mem _ fun N _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, rfl⟩)
    have hd : (fun j => if q = j then (1 : A) else 0) - y ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (F → A)) := by
      refine hsm _ fun p => ?_
      rw [← IsLocalRing.residue_eq_zero_iff, Pi.sub_apply, map_sub, hy, Finset.sum_apply, map_sum]
      have h1 := hcb p p.2
      rw [Finsupp.sum] at h1
      have h2 : ∑ N ∈ cb.support, IsLocalRing.residue A ((lift (cb N) • v N) p) = if (p : ι → ℤ) = q then 1 else 0 := by
        rw [← h1]
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, map_mul, hlift]
        congr 1
        exact map_coeff_prodOneAddXZpow (IsLocalRing.residue A) (p : ι → ℤ) N
      rw [h2]
      by_cases hpq : q = p
      · subst hpq; simp
      · have : ¬ ((p : ι → ℤ) = q) := fun h => hpq (Subtype.ext h.symm)
        simp [hpq, this]
    have := Submodule.add_mem_sup hyN hd
    rwa [add_sub_cancel] at this
  let x : F → A := fun p => if (p : ι → ℤ) = p0 then 1 else 0
  have hx : x ∈ Submodule.span A (Set.range v) := htop Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  refine ⟨c, fun p hp => ?_⟩
  have := congrFun hc ⟨p, hp⟩
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simpa [x, v, Finsupp.sum] using this
end
end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
