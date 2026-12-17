import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations

open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.WeightGrading

variable {kk K' : Type u} [Field kk] [Field K'] [Algebra kk K']

theorem isUnit_one_add_X {N : ℕ} (i : Fin N) : IsUnit (1 + X i : MvPowerSeries (Fin N) K') :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)

noncomputable def oneAddXUnit {N : ℕ} (i : Fin N) : (MvPowerSeries (Fin N) K')ˣ := (isUnit_one_add_X i).unit

theorem coe_oneAddXUnit {N : ℕ} (i : Fin N) : ((oneAddXUnit (K' := K') i : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') = 1 + X i :=
  IsUnit.unit_spec _

noncomputable def characterUnit {N j : ℕ} (e : Fin N → Fin j) (l : Fin j → ℤ) : (MvPowerSeries (Fin N) K')ˣ := ∏ i, oneAddXUnit i ^ l (e i)

theorem characterUnit_zero {N j : ℕ} (e : Fin N → Fin j) : characterUnit (K' := K') e 0 = 1 := by simp [characterUnit]

theorem characterUnit_add {N j : ℕ} (e : Fin N → Fin j) (l l' : Fin j → ℤ) : characterUnit (K' := K') e (l + l') = characterUnit e l * characterUnit e l' := by
  simp only [characterUnit, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem characterUnit_neg {N j : ℕ} (e : Fin N → Fin j) (l : Fin j → ℤ) : characterUnit (K' := K') e (-l) = (characterUnit e l)⁻¹ := by
  simp only [characterUnit, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

variable {N j : ℕ}

noncomputable def weightSubmodule (τ : K' →ₐ[kk] MvPowerSeries (Fin N) K') (e : Fin N → Fin j) (l : Fin j → ℤ) : Submodule kk K' where
  carrier := {x | τ x = C x * ((characterUnit e l : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K')}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    rw [ha, hb, add_mul]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    rw [map_smul, hx, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc, MvPowerSeries.algebraMap_apply]

theorem mem_weightSubmodule {τ : K' →ₐ[kk] MvPowerSeries (Fin N) K'} {e : Fin N → Fin j} {l : Fin j → ℤ} {x : K'} :
    x ∈ weightSubmodule τ e l ↔ τ x = C x * ((characterUnit e l : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') := Iff.rfl

section
variable {N j : ℕ} {τ : K' →ₐ[kk] MvPowerSeries (Fin N) K'} {e : Fin N → Fin j}

theorem one_mem_weightSubmodule_zero : (1 : K') ∈ weightSubmodule τ e 0 := by
  rw [mem_weightSubmodule, characterUnit_zero]; simp

theorem mul_mem_weightSubmodule_add (l l' : Fin j → ℤ) (x y : K') (hx : x ∈ weightSubmodule τ e l) (hy : y ∈ weightSubmodule τ e l') : x * y ∈ weightSubmodule τ e (l + l') := by
  rw [mem_weightSubmodule] at *
  rw [map_mul, hx, hy, characterUnit_add, Units.val_mul, map_mul]; ring

theorem inv_mem_weightSubmodule_neg (l : Fin j → ℤ) (x : K') (hx : x ∈ weightSubmodule τ e l) : x⁻¹ ∈ weightSubmodule τ e (-l) := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact (weightSubmodule τ e (-l)).zero_mem
  rw [mem_weightSubmodule] at *
  have h1 : τ x⁻¹ * τ x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  have h2 : C x⁻¹ * C x = (1 : MvPowerSeries (Fin N) K') := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  rw [characterUnit_neg]
  set u := characterUnit (K' := K') e l
  have hu : ((u : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') * ((u⁻¹ : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') = 1 :=
    Units.mul_inv u
  calc τ x⁻¹ = τ x⁻¹ * (τ x * (C x⁻¹ * ((u⁻¹ : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K'))) := by
        rw [hx]
        have : C x * ((u : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') * (C x⁻¹ * ((u⁻¹ : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K'))
          = (C x⁻¹ * C x) * (((u : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') * ((u⁻¹ : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K')) := by ring
        rw [this, h2, hu, one_mul, mul_one]
    _ = C x⁻¹ * ((u⁻¹ : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') := by rw [← mul_assoc, h1, one_mul]

end

section
variable {N j : ℕ} {τ : K' →ₐ[kk] MvPowerSeries (Fin N) K'} {e : Fin N → Fin j}

private theorem zpow_mul_pow_eq_pow_toNat {R : Type*} [Monoid R] (u : Rˣ) (z : ℤ) (M : ℕ) (h : 0 ≤ z + M) : u ^ z * u ^ M = u ^ (z + M).toNat := by
  rw [← zpow_natCast u M, ← zpow_add, ← zpow_natCast u (z + M).toNat, Int.toNat_of_nonneg h]

theorem characterUnit_mul_prod_one_add_X_pow (l : Fin j → ℤ) (M : ℕ) (h : ∀ a, 0 ≤ l a + M) :
    ((characterUnit (K' := K') e l : (MvPowerSeries (Fin N) K')ˣ) : MvPowerSeries (Fin N) K') * ∏ i : Fin N, (1 + X i) ^ M =
      ∏ i : Fin N, (1 + X i : MvPowerSeries (Fin N) K') ^ (l (e i) + M).toNat := by
  have hu : characterUnit (K' := K') e l * ∏ i : Fin N, oneAddXUnit i ^ M = ∏ i : Fin N, oneAddXUnit i ^ (l (e i) + M).toNat := by
    rw [characterUnit, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_mul_pow_eq_pow_toNat _ _ _ (h (e i))
  have := congrArg (fun w : (MvPowerSeries (Fin N) K')ˣ => (w : MvPowerSeries (Fin N) K')) hu
  simpa only [Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val, coe_oneAddXUnit] using this

theorem eq_zero_of_sum_mem_weightSubmodule_eq_zero (he : Function.Surjective e) (s : Finset (Fin j → ℤ)) (x : (Fin j → ℤ) → K') (hx : ∀ l ∈ s, x l ∈ weightSubmodule τ e l)
    (hs : ∑ l ∈ s, x l = 0) : ∀ l ∈ s, x l = 0 := by
  classical
  set M : ℕ := ∑ l ∈ s, ∑ a : Fin j, (-l a).toNat with hM
  have hMl : ∀ l ∈ s, ∀ a, 0 ≤ l a + M := by
    intro l hl a
    have h1 : (-l a).toNat ≤ M :=
      (Finset.single_le_sum (f := fun a => (-l a).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun l => ∑ a : Fin j, (-l a).toNat) (fun _ _ => Nat.zero_le _) hl)
    have h2 : -l a ≤ ((-l a).toNat : ℤ) := Int.self_le_toNat _
    omega
  set m : (Fin j → ℤ) → Fin N → ℕ := fun l i => (l (e i) + M).toNat with hm
  have hser : ∑ l ∈ s, C (x l) * ∏ i : Fin N, (1 + X i : MvPowerSeries (Fin N) K') ^ m l i = 0 := by
    have h0 : τ (∑ l ∈ s, x l) * ∏ i : Fin N, (1 + X i) ^ M = 0 := by rw [hs, map_zero, zero_mul]
    rw [map_sum, Finset.sum_mul] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(mem_weightSubmodule).1 (hx l hl), mul_assoc, characterUnit_mul_prod_one_add_X_pow l M (hMl l hl)]
  set P : (Fin j → ℤ) → MvPolynomial (Fin N) K' := fun l => MvPolynomial.C (x l) * ∏ i : Fin N, (1 + MvPolynomial.X i) ^ m l i with hP
  have hpol : ∑ l ∈ s, P l = 0 := by
    apply MvPolynomial.coe_injective
    rw [MvPolynomial.coe_zero, ← hser]
    change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hP]
    rw [map_mul, map_prod]
    simp only [map_pow, map_add, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
  let σ : MvPolynomial (Fin N) K' →ₐ[K'] MvPolynomial (Fin N) K' := MvPolynomial.aeval fun i => MvPolynomial.X i - 1
  have hmon : ∀ l, σ (P l) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (m l)) (x l) := by
    intro l
    simp only [hP, map_mul, map_prod, map_pow, map_add, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C, σ]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => by simp)]
    simp
  have hzero : ∑ l ∈ s, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (m l)) (x l) = 0 := by
    have h := congrArg σ hpol
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => (hmon l).symm
  have hinj : ∀ l ∈ s, ∀ l' ∈ s, Finsupp.equivFunOnFinite.symm (m l) = Finsupp.equivFunOnFinite.symm (m l') → l = l' := by
    intro l hl l' hl' h
    have h' : m l = m l' := Finsupp.equivFunOnFinite.symm.injective h
    funext a
    obtain ⟨i, rfl⟩ := he a
    have := congrFun h' i
    simp only [hm] at this
    have e1 := Int.toNat_of_nonneg (hMl l hl (e i))
    have e2 := Int.toNat_of_nonneg (hMl l' hl' (e i))
    omega
  intro l0 hl0
  have hc := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (m l0))) hzero
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero_apply] at hc
  rw [Finset.sum_eq_single l0 (fun l hl hne => by
      rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (hinj l hl l0 hl0 h))])
    (fun h => absurd hl0 h), MvPolynomial.coeff_monomial, if_pos rfl] at hc
  exact hc

theorem iSupIndep_weightSubmodule (he : Function.Surjective e) : iSupIndep (weightSubmodule τ e) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsum : ∑ l ∈ v.support, (v l : K') = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hv
    simpa [DFinsupp.sum] using hv
  ext l
  by_cases hl : l ∈ v.support
  · have := eq_zero_of_sum_mem_weightSubmodule_eq_zero he v.support (fun l => (v l : K')) (fun l _ => (v l).2) hsum l hl
    simp [this]
  · simpa using hl

noncomputable def eigenGrading (he : Function.Surjective e) (hfr : ∀ x : K', ∃ a ∈ ⨆ l, weightSubmodule τ e l, ∃ b ∈ ⨆ l, weightSubmodule τ e l, b ≠ 0 ∧ x = a / b) :
    Desingularization.LogRegularModels.TorusGrading kk K' j where
  pc := weightSubmodule τ e
  one := one_mem_weightSubmodule_zero
  mul := mul_mem_weightSubmodule_add
  inv := inv_mem_weightSubmodule_neg
  indep := iSupIndep_weightSubmodule he
  frac := hfr

end

end Desingularization.SemistableReduction.LevelIdeals.WeightGrading
