import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.MonomialDenominator
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.FullSupport
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {k : Type u} [Field k] [Algebra k Ω] (S : Subalgebra k Ω)
  {r : ℕ} (x : Fin r → S)

theorem isUnitMulLaurentMonomial_of_inv_mem {g : Ω} (hg : g ∈ S) (hg0 : g ≠ 0) (hginv : g⁻¹ ∈ S) :
    IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) g :=
  ⟨g, hg, hg0, hginv, fun _ => 0, by simp⟩

theorem valuation_eq_one_of_inv_mem (hS1 : ∀ s : S, w (s : Ω) ≤ 1) {g : Ω} (hg : g ∈ S) (hg0 : g ≠ 0) (hginv : g⁻¹ ∈ S) :
    w g = 1 := by
  have h1 : w g ≤ 1 := hS1 ⟨g, hg⟩
  have h2 : w g⁻¹ ≤ 1 := hS1 ⟨g⁻¹, hginv⟩
  rw [map_inv₀] at h2
  have hpos : 0 < w g := pos_iff_ne_zero.mpr ((map_ne_zero w).mpr hg0)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

theorem prod_zpow_single {M : Type*} [CommGroupWithZero M] (y : Fin r → M) (i : Fin r) :
    ∏ j, y j ^ ((Pi.single i 1 : Fin r → ℤ) j) = y i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

theorem not_associated_of_ne (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1) {i k : Fin r} (hik : k ≠ i)
    {t : S} (ht : IsUnit t) (he : x k = x i * t) : False := by
  obtain ⟨u, rfl⟩ := ht
  have hu1 : w ((u : S) : Ω) = 1 := by
    have hinv : ((u : S) : Ω)⁻¹ = (((u⁻¹ : Sˣ) : S) : Ω) := by
      have h : ((u : S) : Ω) * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      exact (eq_inv_of_mul_eq_one_right h).symm
    have hu0 : ((u : S) : Ω) ≠ 0 := by
      intro h0
      have : ((u : S) : Ω) * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      rw [h0, zero_mul] at this; exact zero_ne_one this
    exact valuation_eq_one_of_inv_mem w S hS1 (u : S).2 hu0 (hinv ▸ ((u⁻¹ : Sˣ) : S).2)
  have hw : w (x k : Ω) = w (x i : Ω) := by
    rw [he, Subalgebra.coe_mul, map_mul, hu1, mul_one]
  have hxi : w (x i : Ω) ≠ 0 := (map_ne_zero w).mpr (hv.1 i)
  have := hv.2 ((Pi.single k 1 : Fin r → ℤ) - (Pi.single i 1 : Fin r → ℤ)) (by
    simp_rw [Pi.sub_apply]
    have e : ∀ j, w (x j : Ω) ^ ((Pi.single k 1 : Fin r → ℤ) j - (Pi.single i 1 : Fin r → ℤ) j) =
        w (x j : Ω) ^ ((Pi.single k 1 : Fin r → ℤ) j) / w (x j : Ω) ^ ((Pi.single i 1 : Fin r → ℤ) j) := fun j => by
      have h0 : w (x j : Ω) ≠ 0 := (map_ne_zero w).mpr (hv.1 j)
      exact zpow_sub₀ h0 ((Pi.single k 1 : Fin r → ℤ) j) ((Pi.single i 1 : Fin r → ℤ) j)
    simp_rw [e, Finset.prod_div_distrib, prod_zpow_single (fun j => w (x j : Ω)), hw]
    exact div_self hxi)
  have h2 := congrFun this k
  simp [hik] at h2

theorem nonneg_of_mul_prod_zpow_mem (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    {g : Ω} (hg : g ∈ S) (hg0 : g ≠ 0) (hginv : g⁻¹ ∈ S) (a : Fin r → ℤ) (hmem : g * ∏ i, (x i : Ω) ^ a i ∈ S) :
    ∀ i, 0 ≤ a i := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨i, hi⟩ := hneg
  have hx0 : ∀ j, (x j : Ω) ≠ 0 := hv.1
  set ap : Fin r → ℕ := fun j => (a j).toNat
  set am : Fin r → ℕ := fun j => (-a j).toNat
  have hsplit : ∀ j, a j + (am j : ℤ) = (ap j : ℤ) := by
    intro j; simp only [ap, am]; omega
  let s : S := ⟨g * ∏ j, (x j : Ω) ^ a j, hmem⟩
  let gS : S := ⟨g, hg⟩
  have heq : s * ∏ j, x j ^ am j = gS * ∏ j, x j ^ ap j := by
    apply Subtype.ext
    simp only [s, gS, Subalgebra.coe_mul]
    push_cast
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 j), hsplit j]
  have hdvd : x i ∣ gS * ∏ j, x j ^ ap j := by
    rw [← heq]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    apply dvd_pow_self
    simp only [am]; omega
  have hgu : IsUnit gS := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨g⁻¹, hginv⟩, ?_⟩
    apply Subtype.ext
    simp [gS, hg0]
  rcases (hx i).dvd_or_dvd hdvd with h1 | h1
  · exact (hx i).not_isUnit (isUnit_of_dvd_unit h1 hgu)
  · obtain ⟨k, -, hk⟩ := (Prime.dvd_finsetProd_iff (hx i) _).mp h1
    have hk0 : ap k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk
      exact (hx i).not_isUnit (isUnit_of_dvd_one hk)
    have hki : k ≠ i := by
      rintro rfl; apply hk0; simp only [ap]; omega
    obtain ⟨t, ht⟩ := (hx i).dvd_of_dvd_pow hk
    rcases (hx k).irreducible.isUnit_or_isUnit ht with h2 | h2
    · exact (hx i).not_isUnit h2
    · exact not_associated_of_ne w S x hv hS1 hki h2 ht

theorem mul_prod_zpow_mem_of_nonneg {g : Ω} (hg : g ∈ S) (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) :
    g * ∏ i, (x i : Ω) ^ b i ∈ S := by
  apply S.mul_mem hg
  apply S.prod_mem
  intro i _
  rw [← Int.toNat_of_nonneg (hb i), zpow_natCast]
  exact S.pow_mem (x i).2 _

theorem exists_eq_mul_prod_pow_of_isUnitMulLaurentMonomial (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    {h : Ω} (hh : h ∈ S) (hm : IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) h) :
    ∃ g ∈ S, w g = 1 ∧ g⁻¹ ∈ S ∧ ∃ a : Fin r → ℕ, h = g * ∏ i, (x i : Ω) ^ a i := by
  obtain ⟨g, hg, hg0, hginv, a, rfl⟩ := hm
  have hnn := nonneg_of_mul_prod_zpow_mem w S x hx hv hS1 hg hg0 hginv a hh
  refine ⟨g, hg, valuation_eq_one_of_inv_mem w S hS1 hg hg0 hginv, hginv, fun i => (a i).toNat, ?_⟩
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, Int.toNat_of_nonneg (hnn i)]

theorem prod_div_mem_of_multiplicativelyIndependentValues (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    (z : Fin r → Ω) (hz : Desingularization.MultiplicativelyIndependentValues w z) (hzS : ∀ j, z j ∈ S)
    (hzm : ∀ j, IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) (z j)) : ∀ i, (∏ j, z j) / (x i : Ω) ∈ S := by
  classical
  choose g hg hg0 hginv a ha using hzm
  have hnn : ∀ j, ∀ i, 0 ≤ a j i := fun j => nonneg_of_mul_prod_zpow_mem w S x hx hv hS1 (hg j) (hg0 j) (hginv j) (a j) (ha j ▸ hzS j)
  have hw1 : ∀ j, w (g j) = 1 := fun j => valuation_eq_one_of_inv_mem w S hS1 (hg j) (hg0 j) (hginv j)
  intro i
  obtain ⟨j0, hj0⟩ := hasFullSupport.{u} Ω w (fun i => (x i : Ω)) z g a hv hz hw1 ha i
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j0), mul_div_right_comm]
  apply S.mul_mem _ (S.prod_mem (fun j _ => hzS j))
  have hx0 : ∀ k, (x k : Ω) ≠ 0 := hv.1
  have e : z j0 / (x i : Ω) = g j0 * ∏ k, (x k : Ω) ^ (a j0 - (Pi.single i 1 : Fin r → ℤ)) k := by
    rw [ha j0, mul_div_assoc]
    congr 1
    simp_rw [Pi.sub_apply, zpow_sub₀ (hx0 _), Finset.prod_div_distrib,
      prod_zpow_single (fun k => (x k : Ω))]
  rw [e]
  apply mul_prod_zpow_mem_of_nonneg S x (hg j0)
  intro k
  simp only [Pi.sub_apply, Pi.single_apply]
  split_ifs with hk
  · subst hk; have := hnn j0 k; omega
  · simpa using hnn j0 k

theorem exists_pow_div_mem_of_isUnitMulLaurentMonomial (hx : ∀ i, Prime (x i)) (hv : Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω))) (hS1 : ∀ s : S, w (s : Ω) ≤ 1)
    {ζ β : Ω} (hζ : ζ ∈ S) (hdiv : ∀ i, ζ / (x i : Ω) ∈ S) (hβ : β ∈ S)
    (hβm : IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (x i : Ω)) β) : ∃ n : ℕ, ζ ^ n / β ∈ S := by
  obtain ⟨g, hg, hg1, hginv, a, rfl⟩ := exists_eq_mul_prod_pow_of_isUnitMulLaurentMonomial w S x hx hv hS1 hβ hβm
  refine ⟨∑ i, a i, ?_⟩
  have hx0 : ∀ k, (x k : Ω) ≠ 0 := hv.1
  have e : ζ ^ (∑ i, a i) / (g * ∏ i, (x i : Ω) ^ a i) = g⁻¹ * ∏ i, (ζ / (x i : Ω)) ^ a i := by
    rw [← Finset.prod_pow_eq_pow_sum, div_mul_eq_div_div_swap, div_eq_mul_inv _ g, mul_comm]
    congr 1
    rw [← Finset.prod_div_distrib]
    simp_rw [div_pow]
  rw [e]
  exact S.mul_mem hginv (S.prod_mem (fun i _ => S.pow_mem (hdiv i) _))

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
