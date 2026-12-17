import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.SubdivisionMeasure
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveVectors
section

open scoped Classical

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (r : ℕ → ℚ) : Prop := r ∈ c.dualLattice ∧ ∀ q : ℚ, 0 < q → q • r ∈ c.dualLattice → ∃ n : ℕ, q = n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_isPrimitive_inv_smul {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} (hc : c.IsAdmissible) {r : ℕ → ℚ} (hL : r ∈ c.dualLattice) (hP : r ∈ c.positiveOrthant) (h0 : r ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c ((k : ℚ)⁻¹ • r) := by
  obtain ⟨D, hD0, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_common_denominator c hc
  obtain ⟨j0, hj0⟩ : ∃ j, r j ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (funext h)
  have hrj : 0 < r j0 := lt_of_le_of_ne (hP.2 j0) (Ne.symm hj0)
  have bound : ∀ k : ℕ, 0 < k → (k : ℚ)⁻¹ • r ∈ c.dualLattice → k ≤ ⌊(D : ℚ) * r j0⌋₊ := by
    intro k hk hkL
    obtain ⟨z, hz⟩ := hD _ hkL j0
    simp only [Pi.smul_apply, smul_eq_mul] at hz
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    have hpos : (0 : ℚ) < (D : ℚ) * ((k : ℚ)⁻¹ * r j0) :=
      mul_pos (by exact_mod_cast hD0) (mul_pos (inv_pos.mpr hkq) hrj)
    rw [hz] at hpos
    have hz1 : (1 : ℚ) ≤ z := by
      have : (0 : ℤ) < z := by exact_mod_cast hpos
      exact_mod_cast this
    apply Nat.le_floor
    have : (D : ℚ) * r j0 = k * z := by
      rw [← hz]; field_simp
    rw [this]
    nlinarith
  set K : Finset ℕ := (Finset.range (⌊(D : ℚ) * r j0⌋₊ + 1)).filter
    (fun k : ℕ => 0 < k ∧ ((k : ℕ) : ℚ)⁻¹ • r ∈ c.dualLattice)
  have memK : ∀ k : ℕ, 0 < k → (k : ℚ)⁻¹ • r ∈ c.dualLattice → k ∈ K := fun k hk hkL =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound k hk hkL)), hk, hkL⟩
  have h1 : 1 ∈ K := memK 1 one_pos (by simpa using hL)
  set k := K.max' ⟨1, h1⟩
  have hkK : k ∈ K := Finset.max'_mem _ _
  obtain ⟨_, hk0, hkL⟩ := Finset.mem_filter.mp hkK
  refine ⟨k, hk0, hkL, fun q hq hqL => ?_⟩
  have hcop : Int.gcd q.num (q.den : ℤ) = 1 := q.reduced
  have hbez := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
  rw [hcop] at hbez
  have hinv : ((q.den : ℚ))⁻¹ =
      ((Int.gcdA q.num q.den : ℤ) : ℚ) * q + ((Int.gcdB q.num q.den : ℤ) : ℚ) := by
    have hqd : q * q.den = q.num := Rat.mul_den_eq_num q
    have hb : (1 : ℚ) = (q.num : ℚ) * (Int.gcdA q.num q.den : ℚ) +
        (q.den : ℚ) * (Int.gcdB q.num q.den : ℚ) := by
      exact_mod_cast hbez
    have : (((Int.gcdA q.num q.den : ℤ) : ℚ) * q + ((Int.gcdB q.num q.den : ℤ) : ℚ)) * q.den = 1 := by
      linear_combination ((Int.gcdA q.num q.den : ℤ) : ℚ) * hqd - hb
    exact (eq_inv_of_mul_eq_one_left this).symm
  have hL2 : ((q.den : ℚ))⁻¹ • ((k : ℚ)⁻¹ • r) ∈ c.dualLattice := by
    rw [hinv, add_smul, mul_smul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.add_mem_lattice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.zsmul_mem_lattice hqL _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.zsmul_mem_lattice hkL _)
  have hL3 : (((q.den * k : ℕ) : ℚ))⁻¹ • r ∈ c.dualLattice := by
    rw [smul_smul] at hL2
    convert hL2 using 2
    push_cast
    rw [mul_inv]
  have hmem := memK (q.den * k) (Nat.mul_pos q.pos hk0) hL3
  have hle : q.den * k ≤ k := Finset.le_max' _ _ hmem
  have hden : q.den = 1 := by
    have : q.den ≤ 1 := by
      by_contra h
      push Not at h
      have : 2 * k ≤ q.den * k := Nat.mul_le_mul_right _ h
      omega
    have := q.pos
    omega
  have hqnum : q = (q.num : ℚ) := by
    rw [← Rat.num_div_den q, hden]; simp
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨q.num.toNat, ?_⟩
  have : ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) := rfl
  rw [this, Int.toNat_of_nonneg hnum.le]
  exact hqnum

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.isPrimitive_eq_of_pos_smul {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {r s : ℕ → ℚ} (hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c r) (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c s) {δ : ℚ} (hδ : 0 < δ)
    (h : s = δ • r) :
    s = r := by
  obtain ⟨n, hn⟩ := hr.2 δ hδ (h ▸ hs.1)
  have hr' : r = δ⁻¹ • s := by rw [h, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  obtain ⟨n', hn'⟩ := hs.2 δ⁻¹ (inv_pos.mpr hδ) (hr' ▸ hr.1)
  have h1 : (n : ℚ) * n' = 1 := by rw [← hn, ← hn', mul_inv_cancel₀ hδ.ne']
  have h2 : n * n' = 1 := by exact_mod_cast h1
  have h3 : n = 1 := Nat.eq_one_of_mul_eq_one_right h2
  rw [h, hn, h3, Nat.cast_one, one_smul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveVectors
