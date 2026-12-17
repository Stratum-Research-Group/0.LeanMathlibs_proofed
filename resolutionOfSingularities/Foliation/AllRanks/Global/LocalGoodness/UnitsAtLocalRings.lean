import Foliation.AllRanks.Global.LocalGoodness.FrameChangeAssembly
import Foliation.Curves.GlobalStep.KrullAtPoints
import Foliation.Curves.GlobalStep.PreGoodBlowupFromValuations
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.SpreadingOfDeltaEquation

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem isUnitIn_one (R : Subalgebra k L) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k L} {x : L} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_pow {R : Subalgebra k L} {x : L} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact pow_mem hx.2.2 n⟩

theorem isUnitIn_zpow {R : Subalgebra k L} {x : L} (hx : IsUnitIn R x) (z : ℤ) : IsUnitIn R (x ^ z) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitIn_pow hx n
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (isUnitIn_pow hx n)

theorem isUnitIn_prod {R : Subalgebra k L} {ι : Type*} (s : Finset ι) {f : ι → L} (hf : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_div {R : Subalgebra k L} {x y : L} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_mono {R R' : Subalgebra k L} (h : R ≤ R') {x : L} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_of_mem_of_not_nonUnits {R : Subalgebra k L} {x : L} (hx : x ∈ R) (hn : x ∉ nonUnits R) : IsUnitIn R x := by
  by_contra h; exact hn ⟨hx, h⟩

theorem one_not_mem_nonUnits (R : Subalgebra k L) : (1 : L) ∉ nonUnits R := fun h => h.2 (isUnitIn_one R)

variable [Desingularization.PerfectBaseField k]

theorem spanIn_subset_nonUnits {R : Subalgebra k L} (hR : IsLocalSubalgebra R) {S : Set L} (hS : S ⊆ nonUnits R) : spanIn R S ⊆ nonUnits R := by
  intro x hx
  rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hR]
  exact Submodule.span_mono hS hx

theorem mul_mem_nonUnits {R : Subalgebra k L} (hR : IsLocalSubalgebra R) {r x : L} (hr : r ∈ R) (hx : x ∈ nonUnits R) :
    r * x ∈ nonUnits R := by
  rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hR]
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R (nonUnits R) := Submodule.smul_mem _ _ (Submodule.subset_span hx)
  rw [Subalgebra.smul_def] at this
  exact this

theorem pow_mem_nonUnits {R : Subalgebra k L} (hR : IsLocalSubalgebra R) {x : L} (hx : x ∈ nonUnits R) {n : ℕ} (hn : 0 < n) :
    x ^ n ∈ nonUnits R := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  exact mul_mem_nonUnits hR (pow_mem hx.1 m) hx

theorem mem_nonUnits_of_pow {R : Subalgebra k L} {x : L} (hx : x ∈ R) {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ nonUnits R) :
    x ∈ nonUnits R :=
  ⟨hx, fun hu => h.2 (isUnitIn_pow hu n)⟩

theorem eq_of_le_of_ringKrullDim_eq_one {W : Model k L} (hW : IsNormalVariety W) {E Q : Subalgebra k L} (hE : E ∈ W) (hQ : Q ∈ W)
    (hEQ : E ≤ Q) (hE1 : ringKrullDim E = 1) (hQ1 : ringKrullDim Q = 1) : E = Q := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hQs : Q ∈ spec E := ((ChartProperties.normalVarietyProperties k).gen hW hE).2 ⟨hQ, hEQ⟩
  obtain ⟨p, hp, hpiff, hQeq, -⟩ := hb.atPrime hEQ hQs
  obtain ⟨A, hA, hEA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hE
  haveI : IsDiscreteValuationRing E := Curves.GlobalStep.isDiscreteValuationRing_of_chart_point_dim_one hA hEA hE1
  have hEpt : IsPoint E := ⟨A, hA, hEA⟩
  have hEfrac : SpansFractionField E := (hb.pt hEpt).2.2.1
  rcases eq_or_ne p ⊥ with h0 | h0
  · exfalso
    have hfield : IsField Q := by
      refine ⟨⟨0, 1, zero_ne_one⟩, fun a b => mul_comm a b, fun {x} hx => ?_⟩
      have hx0 : (x : L) ≠ 0 := fun h => hx (Subtype.ext h)
      obtain ⟨a, ha, b, hb', hb0, hab⟩ := hEfrac (x : L)
      have hunit : ∀ c ∈ E, c ≠ 0 → IsUnitIn Q c := by
        intro c hc hc0
        by_contra hu
        have : (⟨c, hc⟩ : E) ∈ p := (hpiff ⟨c, hc⟩).2 hu
        rw [h0, Ideal.mem_bot] at this
        exact hc0 (congrArg Subtype.val this)
      have ha0 : a ≠ 0 := by rintro rfl; rw [zero_div] at hab; exact hx0 hab
      have hxu : IsUnitIn Q (x : L) := by rw [hab]; exact isUnitIn_div (hunit a ha ha0) (hunit b hb' hb0)
      exact ⟨⟨(x : L)⁻¹, hxu.2.2⟩, Subtype.ext (by simp [mul_inv_cancel₀ hx0])⟩
    have := ringKrullDim_eq_zero_of_isField hfield
    rw [hQ1] at this
    exact one_ne_zero this
  · have hpm : p.IsMaximal := Ideal.IsPrime.isMaximal hp h0
    have hpeq : p = IsLocalRing.maximalIdeal E := IsLocalRing.eq_maximalIdeal hpm
    apply le_antisymm hEQ
    rw [hQeq, localizationAt]
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hbp, rfl⟩)
    · exact hx
    · rw [hpeq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hbp
      exact ((hb.isU_iff b).2 hbp).2.2

end Gen

end Foliation.AllRanks.Global.LocalGoodness
