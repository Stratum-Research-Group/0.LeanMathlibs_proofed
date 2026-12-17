import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_C {R : Subalgebra k K} {c : K} (hc : c ∈ R) :
    HasCoeffsIn (R : Set K) (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

theorem forall_coeff_div_mem_of_mul_eq_C_mul (m : MonomialOrder σ) {R : Subalgebra k K} {x : K} (hx : x ≠ 0)
    (hpr : ∀ f ∈ R, ∀ g ∈ R, f * g / x ∈ R → f / x ∈ R ∨ g / x ∈ R)
    {H F G : MvPowerSeries σ K} (hH : HasCoeffsIn (R : Set K) H) (hH1 : ∃ e, coeff e H / x ∉ R)
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) (hE : H * F = C x * G) :
    ∀ d, coeff d F / x ∈ R := by
  classical
  by_contra hne
  push Not at hne
  have wf := m.wellFoundedLT_syn
  obtain ⟨s₀, hs₀, hmin₀⟩ := wf.has_min {s | coeff (m.toSyn.symm s) F / x ∉ R}
    (let ⟨d, hd⟩ := hne; ⟨m.toSyn d, by simpa using hd⟩)
  obtain ⟨t₀, ht₀, hmint₀⟩ := wf.has_min {s | coeff (m.toSyn.symm s) H / x ∉ R}
    (let ⟨d, hd⟩ := hH1; ⟨m.toSyn d, by simpa using hd⟩)
  set d₀ := m.toSyn.symm s₀ with hd₀
  set e₀ := m.toSyn.symm t₀ with he₀
  have key : coeff (e₀ + d₀) (H * F) / x ∈ R := by
    rw [hE, coeff_C_mul, mul_div_cancel_left₀ _ hx]; exact hG _
  rw [coeff_mul] at key
  have hmem : (e₀, d₀) ∈ Finset.HasAntidiagonal.antidiagonal (e₀ + d₀) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  rw [← Finset.add_sum_erase _ _ hmem, add_div] at key
  have hrest : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (e₀ + d₀)).erase (e₀, d₀), coeff p.1 H * coeff p.2 F) / x ∈ R := by
    rw [Finset.sum_div]
    refine Subalgebra.sum_mem _ fun p hp => ?_
    obtain ⟨hne', hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases lt_trichotomy (m.toSyn p.2) s₀ with h | h | h
    · have : coeff p.2 F / x ∈ R := by
        by_contra hc
        exact hmin₀ (m.toSyn p.2) (by simpa using hc) h
      rw [mul_div_assoc]; exact Subalgebra.mul_mem _ (hH _) this
    · exfalso
      have h2 : p.2 = d₀ := by rw [hd₀, ← h]; simp
      have h1 : p.1 = e₀ := by
        rw [h2] at hp; exact add_right_cancel hp
      exact hne' (Prod.ext h1 h2)
    · have ht : m.toSyn p.1 < t₀ := by
        have hs : m.toSyn p.1 + m.toSyn p.2 = t₀ + s₀ := by
          rw [← map_add, hp, map_add, he₀, hd₀]; simp
        by_contra hc; push Not at hc
        have := add_lt_add_of_le_of_lt hc h
        rw [hs] at this; exact lt_irrefl _ this
      have : coeff p.1 H / x ∈ R := by
        by_contra hc
        exact hmint₀ (m.toSyn p.1) (by simpa using hc) ht
      rw [mul_comm, mul_div_assoc]; exact Subalgebra.mul_mem _ (hF _) this
  have hCoeffProdDivMem : coeff e₀ H * coeff d₀ F / x ∈ R := by
    have := Subalgebra.sub_mem _ key hrest
    simpa using this
  rcases hpr _ (hH _) _ (hF _) hCoeffProdDivMem with h | h
  · exact ht₀ h
  · exact hs₀ h

def IsCancellableDenominator (R : Subalgebra k K) (H : MvPowerSeries σ K) (y : K) : Prop :=
  y ∈ R ∧ y ≠ 0 ∧ ∀ F G : MvPowerSeries σ K, HasCoeffsIn (R : Set K) F → HasCoeffsIn (R : Set K) G → H * F = C y * G →
    HasCoeffsIn (R : Set K) (F * C y⁻¹)

theorem isCancellableDenominator_of_isUnitIn {R : Subalgebra k K} {H : MvPowerSeries σ K} {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : IsCancellableDenominator R H u :=
  ⟨hu.1, hu.2.1, fun F _ hF _ _ => hasCoeffsIn_mul hF (hasCoeffsIn_C hu.2.2)⟩

theorem isCancellableDenominator_mul {R : Subalgebra k K} {H : MvPowerSeries σ K} {y₁ y₂ : K} (h₁ : IsCancellableDenominator R H y₁)
    (h₂ : IsCancellableDenominator R H y₂) : IsCancellableDenominator R H (y₁ * y₂) := by
  refine ⟨Subalgebra.mul_mem _ h₁.1 h₂.1, mul_ne_zero h₁.2.1 h₂.2.1, fun F G hF hG hE => ?_⟩
  have hG' : HasCoeffsIn (R : Set K) (C y₂ * G) := hasCoeffsIn_mul (hasCoeffsIn_C h₂.1) hG
  have hF₁ := h₁.2.2 F (C y₂ * G) hF hG' (by rw [hE, map_mul, mul_assoc])
  have hE₁ : H * (F * C y₁⁻¹) = C y₂ * G := by
    rw [← mul_assoc, hE, map_mul]
    calc C y₁ * C y₂ * G * C y₁⁻¹ = C (y₁ * y₁⁻¹) * C y₂ * G := by rw [map_mul]; ring
      _ = C y₂ * G := by rw [mul_inv_cancel₀ h₁.2.1, map_one, one_mul]
  have := h₂.2.2 _ G hF₁ hG hE₁
  rwa [mul_assoc, ← map_mul, ← mul_inv] at this

theorem isCancellableDenominator_pow {R : Subalgebra k K} {H : MvPowerSeries σ K} {y : K} (h : IsCancellableDenominator R H y) (n : ℕ) :
    IsCancellableDenominator R H (y ^ n) := by
  induction n with
  | zero => simpa using isCancellableDenominator_of_isUnitIn (H := H) (R := R) ⟨Subalgebra.one_mem _, one_ne_zero, by simpa using Subalgebra.one_mem R⟩
  | succ n ih => rw [pow_succ]; exact isCancellableDenominator_mul ih h

theorem isCancellableDenominator_of_prime (m : MonomialOrder σ) {R : Subalgebra k K} {H : MvPowerSeries σ K} {x : K}
    (hxR : x ∈ R) (hx : x ≠ 0) (hpr : ∀ f ∈ R, ∀ g ∈ R, f * g / x ∈ R → f / x ∈ R ∨ g / x ∈ R)
    (hH : HasCoeffsIn (R : Set K) H) (hH1 : ∃ e, coeff e H / x ∉ R) : IsCancellableDenominator R H x := by
  refine ⟨hxR, hx, fun F G hF hG hE => ?_⟩
  have := forall_coeff_div_mem_of_mul_eq_C_mul m hx hpr hH hH1 hF hG hE
  intro d
  rw [coeff_mul_C, ← div_eq_mul_inv]; exact this d

theorem isCancellableDenominator_prod_pow {R : Subalgebra k K} {H : MvPowerSeries σ K} {r : ℕ} (x : Fin r → K)
    (hx : ∀ i, IsCancellableDenominator R H (x i)) (β : Fin r → ℕ) : IsCancellableDenominator R H (∏ i, x i ^ β i) := by
  refine Finset.prod_induction _ (IsCancellableDenominator R H) (fun a b ha hb => isCancellableDenominator_mul ha hb) ?_ fun i _ => isCancellableDenominator_pow (hx i) _
  exact isCancellableDenominator_of_isUnitIn ⟨Subalgebra.one_mem _, one_ne_zero, by simpa using Subalgebra.one_mem R⟩

theorem zpow_mul_pow_neg_toNat {x : K} (hx : x ≠ 0) (n : ℤ) : x ^ n * x ^ (-n).toNat = x ^ n.toNat := by
  rcases le_or_gt 0 n with h | h
  · have h1 : (-n).toNat = 0 := by omega
    rw [h1, pow_zero, mul_one, ← zpow_natCast, Int.toNat_of_nonneg h]
  · have h1 : n.toNat = 0 := by omega
    rw [h1, pow_zero, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hx]; simp

theorem hasCoeffsIn_of_C_mul_of_unit_mul_prod_zpow (m : MonomialOrder σ) {R : Subalgebra k K} {r : ℕ} (x : Fin r → K)
    (hxR : ∀ i, x i ∈ R) (hx0 : ∀ i, x i ≠ 0)
    (hpr : ∀ i, ∀ f ∈ R, ∀ g ∈ R, f * g / x i ∈ R → f / x i ∈ R ∨ g / x i ∈ R)
    {H F G : MvPowerSeries σ K} (hH : HasCoeffsIn (R : Set K) H) (hH1 : ∀ i, ∃ e, coeff e H / x i ∉ R)
    {b : K} (α : Fin r → ℤ) (hb : Desingularization.LogRegularModels.IsUnitIn R (b / ∏ i, x i ^ α i))
    (hF : HasCoeffsIn (R : Set K) (C b * F)) (hG : HasCoeffsIn (R : Set K) G) (hE : H * F = G) :
    HasCoeffsIn (R : Set K) F := by
  set u := b / ∏ i, x i ^ α i
  have hP : (∏ i, x i ^ α i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  set y := u * ∏ i, x i ^ (α i).toNat
  have hy : y = b * ∏ i, x i ^ (-α i).toNat := by
    simp only [y, u]
    rw [div_mul_eq_mul_div, div_eq_iff hP, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm]; exact (zpow_mul_pow_neg_toNat (hx0 i) (α i)).symm
  have hgood : IsCancellableDenominator R H y := isCancellableDenominator_mul (isCancellableDenominator_of_isUnitIn hb) (isCancellableDenominator_prod_pow x (fun i => isCancellableDenominator_of_prime m (hxR i) (hx0 i) (hpr i) hH (hH1 i)) _)
  have hF₀ : HasCoeffsIn (R : Set K) (C y * F) := by
    rw [hy, map_mul, mul_comm (C b), mul_assoc]
    exact hasCoeffsIn_mul (hasCoeffsIn_C (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hxR i) _)) hF
  have := hgood.2.2 (C y * F) G hF₀ hG (by rw [← hE]; ring)
  have e : C y * F * C y⁻¹ = F := by
    rw [mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hgood.2.1, map_one, one_mul]
  rwa [e] at this

end Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
