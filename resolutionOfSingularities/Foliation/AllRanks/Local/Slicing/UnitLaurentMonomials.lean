import Foliation.AllRanks.Local.Slicing.FractionImageRelation

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace Foliation.AllRanks.Local.Slicing

section

open Polynomial

section ULau

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K) {r : ℕ} (xp : Fin r → S)

def IsUnitMulLaurentMonomial (z : K) : Prop := ∃ w : S, IsUnit w ∧ ∃ b : Fin r → ℤ, z = (w : K) * ∏ j, (xp j : K) ^ b j

variable {S xp}

theorem isUnitMulLaurentMonomial_one' : IsUnitMulLaurentMonomial S xp 1 := ⟨1, isUnit_one, 0, by simp⟩

theorem isUnitMulLaurentMonomial_mul' (hxp : ∀ j, (xp j : K) ≠ 0) {z z' : K} (h1 : IsUnitMulLaurentMonomial S xp z) (h2 : IsUnitMulLaurentMonomial S xp z') :
    IsUnitMulLaurentMonomial S xp (z * z') := by
  obtain ⟨w, hw, b, rfl⟩ := h1
  obtain ⟨w', hw', b', rfl⟩ := h2
  refine ⟨w * w', hw.mul hw', b + b', ?_⟩
  simp only [Subalgebra.coe_mul, Pi.add_apply]
  have : (∏ j, (xp j : K) ^ (b j + b' j)) = (∏ j, (xp j : K) ^ b j) * ∏ j, (xp j : K) ^ b' j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hxp j) _ _
  rw [this]; ring

theorem isUnitMulLaurentMonomial_pow' (hxp : ∀ j, (xp j : K) ≠ 0) {z : K} (h : IsUnitMulLaurentMonomial S xp z) (m : ℕ) : IsUnitMulLaurentMonomial S xp (z ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isUnitMulLaurentMonomial_one'
  | succ m ih => rw [pow_succ]; exact isUnitMulLaurentMonomial_mul' hxp ih h

theorem isUnitMulLaurentMonomial_multiset_prod (hxp : ∀ j, (xp j : K) ≠ 0) (s : Multiset K) (h : ∀ z ∈ s, IsUnitMulLaurentMonomial S xp z) :
    IsUnitMulLaurentMonomial S xp s.prod :=
  Multiset.prod_induction _ s (fun a b ha hb => isUnitMulLaurentMonomial_mul' hxp ha hb) isUnitMulLaurentMonomial_one' h

theorem isUnitMulLaurentMonomial_finset_prod (hxp : ∀ j, (xp j : K) ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitMulLaurentMonomial S xp (f i)) : IsUnitMulLaurentMonomial S xp (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitMulLaurentMonomial_one'
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMulLaurentMonomial_mul' hxp (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitMulLaurentMonomial_unit_mul_monomial (w : S) (hw : IsUnit w) (b : Fin r → ℕ) : IsUnitMulLaurentMonomial S xp ((w : K) * ∏ j, (xp j : K) ^ b j) :=
  ⟨w, hw, fun j => (b j : ℤ), by simp [zpow_natCast]⟩

theorem isUnitMulLaurentMonomial_unit_mul_laurentMonomial (w : S) (hw : IsUnit w) (b : Fin r → ℤ) : IsUnitMulLaurentMonomial S xp ((w : K) * ∏ j, (xp j : K) ^ b j) :=
  ⟨w, hw, b, rfl⟩

end ULau

section Deriv

theorem derivative_eval_root_eq_leadingCoeff_mul_prod {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] (p : K[X]) {a : K} (ha : a ∈ p.roots) :
    p.derivative.eval a = p.leadingCoeff * ((p.roots.erase a).map (fun b => a - b)).prod := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  conv_lhs => rw [← hsplit]
  rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative ha]

end Deriv

section ULauF

open MvPowerSeries

variable {σ : Type*} [Fintype σ] {κ : Type*} [Field κ] {r : ℕ} (xv : Fin r → σ)

def IsUnitMulMonomialPowerSeries (x : FractionRing (MvPowerSeries σ κ)) : Prop :=
  ∃ w : MvPowerSeries σ κ, IsUnit w ∧ ∃ b : Fin r → ℤ,
    x = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) w *
      ∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ b j

variable {xv}

theorem isUnitMulMonomialPowerSeries_mul (hxv : ∀ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ) ≠ 0) {x y : FractionRing (MvPowerSeries σ κ)}
    (hx : IsUnitMulMonomialPowerSeries xv x) (hy : IsUnitMulMonomialPowerSeries xv y) : IsUnitMulMonomialPowerSeries xv (x * y) := by
  obtain ⟨w, hw, b, rfl⟩ := hx
  obtain ⟨w', hw', b', rfl⟩ := hy
  have hy0 : ∀ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ≠ 0 := fun j =>
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hxv j)
  refine ⟨w * w', hw.mul hw', b + b', ?_⟩
  rw [_root_.map_mul]
  have : (∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ (b + b') j) =
      (∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ b j) *
        ∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ b' j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hy0 j) _ _
  rw [this]; ring

theorem isUnitMulMonomialPowerSeries_inv (hxv : ∀ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ) ≠ 0) {x : FractionRing (MvPowerSeries σ κ)}
    (hx : IsUnitMulMonomialPowerSeries xv x) : IsUnitMulMonomialPowerSeries xv x⁻¹ := by
  obtain ⟨w, hw, b, rfl⟩ := hx
  obtain ⟨u, rfl⟩ := hw
  refine ⟨↑u⁻¹, Units.isUnit _, -b, ?_⟩
  have hu : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (u : MvPowerSeries σ κ) *
      algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (↑u⁻¹ : MvPowerSeries σ κ) = 1 := by
    rw [← _root_.map_mul, Units.mul_inv, _root_.map_one]
  rw [mul_inv, (eq_inv_of_mul_eq_one_right hu).symm, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.neg_apply, zpow_neg]

theorem isUnitMulMonomialPowerSeries_pow (hxv : ∀ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ) ≠ 0) {x : FractionRing (MvPowerSeries σ κ)}
    (hx : IsUnitMulMonomialPowerSeries xv x) (m : ℕ) : IsUnitMulMonomialPowerSeries xv (x ^ m) := by
  induction m with
  | zero => exact ⟨1, isUnit_one, 0, by simp⟩
  | succ m ih => rw [pow_succ]; exact isUnitMulMonomialPowerSeries_mul hxv ih hx

theorem isUnitMulMonomialPowerSeries_finset_prod (hxv : ∀ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ) ≠ 0) {ι : Type*} (s : Finset ι)
    (f : ι → FractionRing (MvPowerSeries σ κ)) (h : ∀ i ∈ s, IsUnitMulMonomialPowerSeries xv (f i)) : IsUnitMulMonomialPowerSeries xv (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨1, isUnit_one, 0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMulMonomialPowerSeries_mul hxv (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitMulMonomialPowerSeries_mul_isOneAddMem (hr : 0 < r) {x z : FractionRing (MvPowerSeries σ κ)} (hx : IsUnitMulMonomialPowerSeries xv x) {M : ℕ} (hM : 1 ≤ M)
    (hz : IsOneAddMem (Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ M) z) : IsUnitMulMonomialPowerSeries xv (x * z) := by
  obtain ⟨w, hw, b, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hz
  have hu : IsUnit (1 + s) := isUnit_one_add_of_mem_maximalIdeal (span_prod_X_pow_le_maximalIdeal xv hr hM hs)
  exact ⟨w * (1 + s), hw.mul hu, b, by rw [_root_.map_mul]; ring⟩

theorem exists_add_eq_mul_one_add_of_unit_laurentMonomial (hxv : ∀ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ) ≠ 0) {x : FractionRing (MvPowerSeries σ κ)}
    (w : MvPowerSeries σ κ) (hw : IsUnit w) (μ : Fin r → ℤ) {c : ℕ} (hμ : ∀ j, μ j ≤ c)
    (hx : x = algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) w *
      ∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ μ j)
    {ε : MvPowerSeries σ κ} {M : ℕ} (hM : c ≤ M) (hε : ε ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ M) :
    ∃ ρ ∈ Ideal.span {∏ j, (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)} ^ (M - c),
      x + algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ε =
        x * algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (1 + ρ) := by
  obtain ⟨ρ0, hρ0, hρe⟩ := exists_mem_pow_sub_mul_laurentMonomial (fun j => (MvPowerSeries.X (xv j) : MvPowerSeries σ κ)) hxv hM μ hμ hε
  obtain ⟨u, rfl⟩ := hw
  refine ⟨↑u⁻¹ * ρ0, Ideal.mul_mem_left _ _ hρ0, ?_⟩
  have hy0 : ∀ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ≠ 0 := fun j =>
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hxv j)
  have hp : (∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ μ j) *
      ∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ (-μ j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by rw [← zpow_add₀ (hy0 j), add_neg_cancel, zpow_zero]
  have hu : algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (u : MvPowerSeries σ κ) *
      algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (↑u⁻¹ : MvPowerSeries σ κ) = 1 := by
    rw [← _root_.map_mul, Units.mul_inv, _root_.map_one]
  rw [hx, _root_.map_add, _root_.map_one, _root_.map_mul, ← hρe]
  linear_combination (-(algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ε) *
    (∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ μ j) *
      ∏ j, algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) (MvPowerSeries.X (xv j)) ^ (-μ j)) * hu +
    (-(algebraMap (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) ε)) * hp

end ULauF

section Bound

theorem exists_uniform_bound_of_monotone {α : Type*} (s : Finset α) (Pr : α → ℕ → Prop)
    (hmono : ∀ a m m', m ≤ m' → Pr a m → Pr a m') (h : ∀ a ∈ s, ∃ m, Pr a m) : ∃ M, ∀ a ∈ s, Pr a M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a s ha ih =>
    obtain ⟨M1, hM1⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨M2, hM2⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max M1 M2, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hmono _ _ _ (le_max_right _ _) hM2
    · exact hmono _ _ _ (le_max_left _ _) (hM1 b hb)

end Bound

end

end Foliation.AllRanks.Local.Slicing
