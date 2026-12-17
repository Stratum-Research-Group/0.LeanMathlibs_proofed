import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MaximalIdealOfDifferentials
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u
variable {K : Type u} [Field K] {r rb : ℕ}

def recentredUnits (e : Fin r → Kˣ) (σ : (Fin rb → ℤ) →+ (Fin r → ℤ)) : Fin rb → Kˣ :=
  fun i => ∏ j, e j ^ (σ (Pi.single i 1) j)

theorem prod_zpow_sum {ι : Type*} (e : Fin r → Kˣ) (s : Finset ι) (f : ι → Fin r → ℤ) :
    (∏ j, e j ^ (∑ i ∈ s, f i) j : Kˣ) = ∏ i ∈ s, ∏ j, e j ^ f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih, ← Finset.prod_mul_distrib]
    simp [zpow_add]

theorem prod_zpow_smul (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) :
    (∏ j, e j ^ (n • a) j : Kˣ) = (∏ j, e j ^ a j) ^ n := by
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem prod_zpow_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    (∏ j, e j ^ (a + b) j : Kˣ) = (∏ j, e j ^ a j) * ∏ j, e j ^ b j := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.add_apply, zpow_add]

theorem unitMonomial_recentredUnits (e : Fin r → Kˣ) (σ : (Fin rb → ℤ) →+ (Fin r → ℤ)) (a : Fin rb → ℤ) :
    unitMonomial (recentredUnits e σ) a = unitMonomial e (σ a) := by
  unfold unitMonomial recentredUnits
  congr 1
  have hσ : σ a = ∑ i, a i • σ (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_zsmul]
    congr 1
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hσ, prod_zpow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_zpow_smul]

theorem unitMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial; rw [prod_zpow_add]; push_cast; rfl

theorem unitMonomial_neg (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e (-a) = (unitMonomial e a)⁻¹ := by
  unfold unitMonomial
  have : (∏ j, e j ^ (-a) j : Kˣ) = (∏ j, e j ^ a j)⁻¹ := by
    rw [show -a = (-1 : ℤ) • a by simp, prod_zpow_smul, zpow_neg_one]
  rw [this, Units.val_inv_eq_inv_val]

theorem unitMonomial_sub (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  rw [sub_eq_add_neg, unitMonomial_add, unitMonomial_neg, div_eq_mul_inv]

theorem unitMonomial_ne_zero (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

section
variable {k : Type u} [CommRing k] [Algebra k K] (R : Subalgebra k K)

theorem isUnitIn_mul {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_unitMonomial_zero (e : Fin r → Kˣ) : IsUnitIn R (unitMonomial e 0) := by
  have h : unitMonomial e 0 = 1 := by simp [unitMonomial]
  rw [h]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

def unitFace (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {q | q ∈ Q ∧ IsUnitIn R (unitMonomial e q)}
  zero_mem' := ⟨Q.zero_mem, isUnitIn_unitMonomial_zero R e⟩
  add_mem' := fun ha hb => ⟨Q.add_mem ha.1 hb.1, by rw [unitMonomial_add]; exact isUnitIn_mul R ha.2 hb.2⟩

variable {R}

theorem unitFace_le (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : unitFace R e Q ≤ Q := fun _ h => h.1

theorem mem_unitFace_of_add_mem_unitFace (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) :
    ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ unitFace R e Q → a ∈ unitFace R e Q := by
  intro a ha b hb hab
  refine ⟨ha, hQR a ha, unitMonomial_ne_zero e a, ?_⟩
  have h : (unitMonomial e a)⁻¹ = unitMonomial e b * (unitMonomial e (a + b))⁻¹ := by
    rw [unitMonomial_add, mul_inv, ← mul_assoc, mul_comm (unitMonomial e b), mul_assoc, mul_inv_cancel₀ (unitMonomial_ne_zero e b),
      mul_one]
  rw [h]; exact R.mul_mem (hQR b hb) hab.2.2.2

theorem isUnitIn_unitMonomial_of_mem_span (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (x : Fin r → ℤ)
    (hx : x ∈ Submodule.span ℤ (unitFace R e Q : Set (Fin r → ℤ))) : IsUnitIn R (unitMonomial e x) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_span_iff_exists_sub _ x).1 hx
  rw [unitMonomial_sub, div_eq_mul_inv]
  exact isUnitIn_mul R ha.2 (isUnitIn_inv R hb.2)

theorem unitMonomial_recentredUnits_projection (e : Fin r → Kˣ) {f : ℕ} (pb : (Fin r → ℤ) →+ (Fin rb → ℤ)) (σ : (Fin rb → ℤ) →+ (Fin r → ℤ))
    (γ : (Fin r → ℤ) →+ (Fin f → ℤ)) (g : Fin f → (Fin r → ℤ))
    (hdec : ∀ x, x = σ (pb x) + ∑ i, γ x i • g i) (x : Fin r → ℤ) :
    unitMonomial (recentredUnits e σ) (pb x) = unitMonomial e x * (unitMonomial e (∑ i, γ x i • g i))⁻¹ := by
  rw [unitMonomial_recentredUnits]
  have h : σ (pb x) = x - ∑ i, γ x i • g i := by
    rw [eq_sub_iff_add_eq]; exact (hdec x).symm
  rw [h, unitMonomial_sub, div_eq_mul_inv]

theorem sum_smul_mem_span {f : ℕ} (Fc : AddSubmonoid (Fin r → ℤ)) (g : Fin f → (Fin r → ℤ))
    (hg : ∀ i, g i ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ))) (c : Fin f → ℤ) :
    (∑ i, c i • g i) ∈ Submodule.span ℤ (Fc : Set (Fin r → ℤ)) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg i)

end

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
