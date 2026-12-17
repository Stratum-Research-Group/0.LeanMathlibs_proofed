import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrincipalMaximalIdealStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
namespace MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma isUnitIn_zpow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow hx n
  · rw [zpow_negSucc]
    exact isUnitIn_inv (isUnitIn_pow hx _)

lemma ord_eq_of_isUnitIn_div_zpow {π : IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg : g ∈ boundaryMonoid π ξ) (hgU : ¬ IsUnitIn ξ g)
    (hall : ∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) {x : K} {n : ℤ} (hx : IsUnitIn ξ (x / g ^ n)) :
    ord π ξ x = n := by
  have h : ∃ n : ℤ, ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg, hgU, hall, hx⟩
  unfold ord
  rw [dif_pos h]
  obtain ⟨g', hg', hg'U, hall', hxg'⟩ := h.choose_spec
  have hg0 : g ≠ 0 := hg.2.1
  have hg'0 : g' ≠ 0 := hg'.2.1
  obtain ⟨q, hq⟩ := hall' g hg
  obtain ⟨q', hq'⟩ := hall g' hg'
  have h2 := isUnitIn_mul (isUnitIn_pow hq' q) hq
  have e2 : (g' / g ^ q') ^ q * (g / g' ^ q) = g ^ ((1 : ℤ) - (q' * q : ℕ)) := by
    rw [zpow_sub₀ hg0, zpow_one, zpow_natCast, div_pow, ← pow_mul]
    field_simp
  rw [e2] at h2
  have h3 := eq_zero_of_isUnitIn_zpow hg.1 hg0 hgU h2
  have hqq : q' * q = 1 := by omega
  have hq1 : q = 1 := Nat.eq_one_of_mul_eq_one_left hqq
  rw [hq1, pow_one] at hq
  set n' := h.choose
  have h4 := isUnitIn_mul (isUnitIn_div hx hxg') (isUnitIn_zpow hq n')
  have e4 : x / g ^ n / (x / g' ^ n') * (g / g') ^ n' = g ^ (n' - n) := by
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hx
      exact hx.2.1 rfl
    rw [div_zpow, zpow_sub₀ hg0]
    field_simp
  rw [e4] at h4
  have h5 := eq_zero_of_isUnitIn_zpow hg.1 hg0 hgU h4
  omega
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma monomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (-a) = (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a)⁻¹ := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial, zpow_neg, Finset.prod_inv_distrib]

lemma monomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a - b) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg, div_eq_mul_inv]

lemma exists_isUnitIn_monomial_div_zpow {π : IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg0 : g ≠ 0)
    (hall : ∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) {r : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQM : ∀ b ∈ Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b ∈ boundaryMonoid π ξ) (a : Fin r → ℤ) : ∃ n : ℤ, IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a / g ^ n) := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hQ]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem b hb =>
    obtain ⟨n, hn⟩ := hall _ (hQM b hb)
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  | zero => exact ⟨0, by rw [monomial_zero, zpow_zero, div_one]; exact isUnitIn_one ξ⟩
  | add a b _ _ iha ihb =>
    obtain ⟨n, hn⟩ := iha
    obtain ⟨m, hm⟩ := ihb
    refine ⟨n + m, ?_⟩
    have e1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a + b) / g ^ (n + m) = (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a / g ^ n) * (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b / g ^ m) := by
      rw [monomial_add, zpow_add₀ hg0]; field_simp
    rw [e1]; exact isUnitIn_mul hn hm
  | neg a _ iha =>
    obtain ⟨n, hn⟩ := iha
    refine ⟨-n, ?_⟩
    have e1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (-a) / g ^ (-n) = (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a / g ^ n)⁻¹ := by
      rw [monomial_neg, zpow_neg, inv_div, div_inv_eq_mul, inv_mul_eq_div]
    rw [e1]; exact isUnitIn_inv hn

lemma mem_iff_nonneg_of_isUnitIn_div_zpow {ξ : Subalgebra k K} {g : K} (hg : g ∈ ξ) (hg0 : g ≠ 0) (hgU : ¬ IsUnitIn ξ g) {x : K}
    {n : ℤ} (hx : IsUnitIn ξ (x / g ^ n)) : x ∈ ξ ↔ 0 ≤ n := by
  constructor
  · intro hxξ
    by_contra hn
    push Not at hn
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    apply hgU
    have e1 : x / g ^ n = x * g ^ m * g := by
      rw [hm, zpow_neg, div_inv_eq_mul, zpow_add₀ hg0, zpow_natCast, zpow_one, mul_assoc]
    rw [e1, mul_comm] at hx
    exact isUnitIn_of_mul_left hg (ξ.mul_mem hxξ (ξ.pow_mem hg m)) hx
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    have e1 : x = (x / g ^ (m : ℤ)) * g ^ m := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hg0)]
    rw [e1]
    exact ξ.mul_mem hx.1 (ξ.pow_mem hg m)
end
end MonomialCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
