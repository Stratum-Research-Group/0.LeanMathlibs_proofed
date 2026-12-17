import Mathlib
import Foliation.Curves.GlobalStep.PhiNonposAtGoodPoint
import Foliation.Curves.GlobalStep.AbhyankarZariskiDivisorial
import Foliation.Curves.GaloisCharts.SaturationRestrictedDerivation

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels IsLocalRing

universe u

section DivVal

variable {K : Type u} [Field K]

def valueDivNat (e : ℕ) : WithTop ℤ → WithTop ℤ := WithTop.map (fun z : ℤ => z / (e : ℤ))

theorem valueDivNat_mono {e : ℕ} (he : 0 < e) : Monotone (valueDivNat e) := by
  intro a b h
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a =>
      simp only [valueDivNat, WithTop.map_coe, WithTop.coe_le_coe]
      exact Int.ediv_le_ediv (by exact_mod_cast he) (by exact_mod_cast h)

theorem valueDivNat_top (e : ℕ) : valueDivNat e ⊤ = ⊤ := rfl

theorem valueDivNat_coe_mul {e : ℕ} (he : 0 < e) (z : ℤ) : valueDivNat e (((e : ℤ) * z : ℤ) : WithTop ℤ) = (z : WithTop ℤ) := by
  simp only [valueDivNat, WithTop.map_coe]
  rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast he.ne')]

noncomputable def addValuationDivNat (ν : AddValuation K (WithTop ℤ)) (e : ℕ) (he : 0 < e)
    (hval : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ν x = (((e : ℤ) * z : ℤ) : WithTop ℤ)) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun x => valueDivNat e (ν x)) (by simp [valueDivNat_top])
    (by
      show valueDivNat e (ν 1) = 0
      rw [AddValuation.map_one]
      have := valueDivNat_coe_mul he 0
      simpa using this)
    (by
      intro x y
      show min (valueDivNat e (ν x)) (valueDivNat e (ν y)) ≤ valueDivNat e (ν (x + y))
      rw [← (valueDivNat_mono he).map_min]
      exact valueDivNat_mono he (AddValuation.map_add ν x y))
    (by
      intro x y
      show valueDivNat e (ν (x * y)) = valueDivNat e (ν x) + valueDivNat e (ν y)
      by_cases hx : x = 0
      · subst hx; simp [valueDivNat_top]
      by_cases hy : y = 0
      · subst hy; simp [valueDivNat_top]
      obtain ⟨a, ha⟩ := hval x hx
      obtain ⟨b, hb⟩ := hval y hy
      rw [AddValuation.map_mul, ha, hb, ← WithTop.coe_add, ← mul_add, valueDivNat_coe_mul he, valueDivNat_coe_mul he,
        valueDivNat_coe_mul he, WithTop.coe_add])

theorem addValuationDivNat_apply (ν : AddValuation K (WithTop ℤ)) (e : ℕ) (he : 0 < e)
    (hval : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ν x = (((e : ℤ) * z : ℤ) : WithTop ℤ)) (x : K) :
    addValuationDivNat ν e he hval x = valueDivNat e (ν x) := rfl

theorem withTopInt_nsmul_top {e : ℕ} (he : 0 < e) : e • (⊤ : WithTop ℤ) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_lt he
  rw [succ_nsmul]; exact WithTop.add_top _

theorem addValuation_eq_nsmul_addValuationDivNat (ν : AddValuation K (WithTop ℤ)) (e : ℕ) (he : 0 < e)
    (hval : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ν x = (((e : ℤ) * z : ℤ) : WithTop ℤ)) (x : K) :
    ν x = e • addValuationDivNat ν e he hval x := by
  rw [addValuationDivNat_apply]
  by_cases hx : x = 0
  · subst hx; rw [AddValuation.map_zero, valueDivNat_top, withTopInt_nsmul_top he]
  obtain ⟨z, hz⟩ := hval x hx
  rw [hz, valueDivNat_coe_mul he, ← WithTop.coe_nsmul, nsmul_eq_mul]

theorem withTopInt_eq_zero_of_nsmul_eq_zero {e : ℕ} (he : 0 < e) {a : WithTop ℤ} (h : e • a = 0) : a = 0 := by
  induction a using WithTop.recTopCoe with
  | top => rw [withTopInt_nsmul_top he] at h; exact absurd h (by simp)
  | coe a =>
    rw [← WithTop.coe_nsmul] at h
    have h' : e • a = 0 := by exact_mod_cast h
    rw [nsmul_eq_mul] at h'
    have : a = 0 := by
      rcases mul_eq_zero.1 h' with h1 | h1
      · exact absurd h1 (by exact_mod_cast he.ne')
      · exact h1
    rw [this]; rfl

end DivVal

section Nontriv

theorem exists_addValuation_ne_zero_of_algebraic {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (μ : AddValuation L (WithTop ℤ)) (s : L) (hs : μ s = 1) :
    ∃ x : K, x ≠ 0 ∧ μ (algebraMap K L x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hK : ∀ x : K, 0 ≤ μ (algebraMap K L x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · rw [hcon x hx]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  set t := s⁻¹ with ht
  have hmt : μ t = ((-1 : ℤ) : WithTop ℤ) := by
    rw [ht, AddValuation.map_inv, hs]; rfl
  have hint : IsIntegral K t := Algebra.IsIntegral.isIntegral t
  set p := minpoly K t with hp
  have hmon : p.Monic := minpoly.monic hint
  set d := p.natDegree with hd
  have hdpos : 0 < d := minpoly.natDegree_pos hint
  have h0 : Polynomial.aeval t p = 0 := minpoly.aeval K t
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul] at h0
  have hlow : (((1 : ℤ) - d : ℤ) : WithTop ℤ) ≤ μ (∑ i ∈ Finset.range d, p.coeff i • t ^ i) := by
    apply AddValuation.map_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow, hmt, ← WithTop.coe_nsmul]
    calc (((1 : ℤ) - d : ℤ) : WithTop ℤ) ≤ ((i • (-1 : ℤ) : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_le_coe, nsmul_eq_mul]; omega
      _ ≤ _ := le_add_of_nonneg_left (hK _)
  have htop : μ (t ^ d) = ((-(d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hmt, ← WithTop.coe_nsmul, nsmul_eq_mul]; congr 1; ring
  have hlt : μ (t ^ d) < μ (∑ i ∈ Finset.range d, p.coeff i • t ^ i) := by
    rw [htop]
    exact lt_of_lt_of_le (by rw [WithTop.coe_lt_coe]; omega) hlow
  have hsum := AddValuation.map_add_of_distinct_val μ (ne_of_gt hlt)
  rw [h0, AddValuation.map_zero, min_eq_right hlt.le, htop] at hsum
  exact WithTop.top_ne_coe hsum

end Nontriv

end Foliation.Curves.GaloisCharts
