import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral
universe u

section

section
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_of_isIntegral_pow {r : ℕ} (hr : r ≠ 0) {z : S} (h : IsIntegral R (z ^ r)) : IsIntegral R z :=
  IsIntegral.of_pow (Nat.pos_of_ne_zero hr) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_add_pow_mul {r : ℕ} (hr : r ≠ 0) {a b Ω : S} (ha : IsIntegral R (a ^ r * Ω)) (hb : IsIntegral R (b ^ r * Ω)) :
    IsIntegral R ((a + b) ^ r * Ω) := by
  rw [add_pow, Finset.sum_mul]
  refine IsIntegral.sum _ fun i hi => ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have ht : IsIntegral R (a ^ i * b ^ (r - i) * Ω) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_of_isIntegral_pow hr ?_
    have e : (a ^ i * b ^ (r - i) * Ω) ^ r = (a ^ r * Ω) ^ i * (b ^ r * Ω) ^ (r - i) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm i r,
        mul_comm (r - i) r]
      have : Ω ^ r = Ω ^ i * Ω ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [this]
      ring
    rw [e]
    exact (ha.pow i).mul (hb.pow (r - i))
  have e2 : a ^ i * b ^ (r - i) * ↑(r.choose i) * Ω = (r.choose i : ℕ) • (a ^ i * b ^ (r - i) * Ω) := by
    rw [nsmul_eq_mul]; ring
  rw [e2]
  exact ht.nsmul _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_mul_pow_mul {r : ℕ} {a b Ω Ω' : S} (ha : IsIntegral R (a ^ r * Ω)) (hb : IsIntegral R (b ^ r * Ω')) :
    IsIntegral R ((a * b) ^ r * (Ω * Ω')) := by
  have e : (a * b) ^ r * (Ω * Ω') = (a ^ r * Ω) * (b ^ r * Ω') := by ring
  rw [e]
  exact ha.mul hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_sum_pow_mul {r : ℕ} (hr : r ≠ 0) {ι : Type*} (s : Finset ι) (a : ι → S) {Ω : S}
    (h : ∀ i ∈ s, IsIntegral R (a i ^ r * Ω)) (h0 : IsIntegral R ((0 : S) ^ r * Ω)) :
    IsIntegral R ((∑ i ∈ s, a i) ^ r * Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_add_pow_mul hr (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (𝒜 : ℤ → AddSubgroup S) [GradedRing 𝒜]
  (r : ℕ) (Uu : Sˣ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (x : S) : Prop := ∀ m : ℤ, IsIntegral R (GradedRing.proj 𝒜 m x ^ r * ((Uu ^ m : Sˣ) : S))

variable {𝒜 r Uu}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_zero_pow_mul_unit (hr : r ≠ 0) (m : ℤ) : IsIntegral R ((0 : S) ^ r * ((Uu ^ m : Sˣ) : S)) := by
  rw [zero_pow hr, zero_mul]; exact isIntegral_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_of_homogeneous (hr : r ≠ 0) {x : S} {m : ℤ} (hx : x ∈ 𝒜 m) (h : IsIntegral R (x ^ r * ((Uu ^ m : Sˣ) : S))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu x := by
  intro j
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 hx j]
  split_ifs with hj
  · subst hj; exact h
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_zero_pow_mul_unit hr j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_add (hr : r ≠ 0) {x y : S} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu (x + y) := by
  intro m
  rw [map_add]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_add_pow_mul hr (hx m) (hy m)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_mul (hr : r ≠ 0) {x y : S} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu (x * y) := by
  classical
  intro m
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒜 x, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒜 y, Finset.sum_mul_sum, map_sum]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_sum_pow_mul hr _ _ (fun ij _ => ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_zero_pow_mul_unit hr m)
  rw [map_sum]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_sum_pow_mul hr _ _ (fun j _ => ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_zero_pow_mul_unit hr m)
  have hmem := SetLike.mul_mem_graded (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 x ij) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 y j)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 hmem m]
  split_ifs with h
  · subst h
    rw [zpow_add, Units.val_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_mul_pow_mul (hx ij) (hy j)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_zero_pow_mul_unit hr m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_proj_zero_of_componentsIntegral (hr : r ≠ 0) {x : S} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu x) : IsIntegral R (GradedRing.proj 𝒜 0 x) := by
  have := hx 0
  rw [zpow_zero, Units.val_one, mul_one] at this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_of_isIntegral_pow hr this

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_grade_of_mul_mem {S : Type u} [CommRing S] (𝒜 : ℤ → AddSubgroup S) [GradedRing 𝒜] {f Y : S} {d m : ℤ}
    (hf : f ∈ 𝒜 d) (hfn : f ∈ nonZeroDivisors S) (hY : f * Y ∈ 𝒜 (d + m)) : Y ∈ 𝒜 m := by
  classical
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒜 Y]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  by_cases hi : i = m
  · subst hi; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 Y i
  · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_left 𝒜 hf Y (d + i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 hY, if_neg (by omega), add_sub_cancel_left] at h1
    have h2 : GradedRing.proj 𝒜 i Y = 0 :=
      (mem_nonZeroDivisors_iff_right.mp hfn) _ (by rw [mul_comm]; exact h1.symm)
    rw [h2]
    exact zero_mem _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral
