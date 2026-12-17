import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProportionalNonunitMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExtensionByIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ProductOrthantFacets

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HeightTwoValuation

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem valuationRing {O : Subalgebra k K} (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationRing O := by
  refine { cond' := fun a b => ?_ }
  by_cases ha : (a : K) = 0
  · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
  by_cases hb : (b : K) = 0
  · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
  rcases hv ((b : K) / a) with h | h
  · refine ⟨⟨_, h⟩, Or.inl (Subtype.ext ?_)⟩
    simp only [MulMemClass.coe_mul]
    field_simp
  · rw [inv_div] at h
    refine ⟨⟨_, h⟩, Or.inr (Subtype.ext ?_)⟩
    simp only [MulMemClass.coe_mul]
    field_simp

theorem not_isField {O : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) : ¬ IsField O := by
  intro hF
  obtain ⟨x, hx⟩ := hO.2.2
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  have hxi : x⁻¹ ∈ O := (hO.1 x).resolve_left hx
  have hne : (⟨x⁻¹, hxi⟩ : O) ≠ 0 := fun h => inv_ne_zero hx0 (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := hF.mul_inv_cancel hne
  have h := congrArg Subtype.val hy
  rw [MulMemClass.coe_mul, OneMemClass.coe_one] at h
  have hyx : (y : K) = x := by
    calc (y : K) = x * (x⁻¹ * y) := by field_simp
      _ = x := by rw [h, mul_one]
  exact hx (hyx ▸ y.2)

theorem isDiscreteValuationRing {O : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) : IsDiscreteValuationRing O := by
  have : IsNoetherianRing O := hO.2.1
  have : ValuationRing O := valuationRing hO.1
  have : IsLocalRing O := ValuationRing.isLocalRing O
  exact ((IsDiscreteValuationRing.TFAE O (not_isField hO)).out 1 2).2 (valuationRing hO.1)

theorem isUnitIn_pow {O : Subalgebra k K} {x : K} (hx : IsUnitIn O x) (n : ℕ) : IsUnitIn O (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one O
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem isUnitIn_of_le {R O : Subalgebra k K} (h : R ≤ O) {x : K} (hx : IsUnitIn R x) : IsUnitIn O x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem exists_pow_div_pow_isUnitIn {O : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) {x y : K} (hx : x ∈ nonUnitsIn O) (hy : y ∈ nonUnitsIn O)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ IsUnitIn O (x ^ a / y ^ c) := by
  have := isDiscreteValuationRing hO
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hx0' : (⟨x, hx.1⟩ : O) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hy0' : (⟨y, hy.1⟩ : O) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0' hϖ
  obtain ⟨m, w, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0' hϖ
  have unitU : ∀ v : Oˣ, IsUnitIn O ((v : O) : K) := fun v => by
    refine ⟨(v : O).2, fun h => v.ne_zero (Subtype.ext h), ?_⟩
    have h1 := congrArg Subtype.val v.mul_inv
    rw [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
    rw [inv_eq_of_mul_eq_one_right h1]; exact (((v⁻¹ : Oˣ) : O)).2
  have hxK : x = ((u : O) : K) * (ϖ : K) ^ n := by
    have h := congrArg Subtype.val hn
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h; exact h
  have hyK : y = ((w : O) : K) * (ϖ : K) ^ m := by
    have h := congrArg Subtype.val hm
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h; exact h
  have pos : ∀ (z : K) (hz : z ∈ nonUnitsIn O) (v : Oˣ) (j : ℕ), z = ((v : O) : K) * (ϖ : K) ^ j → 0 < j := by
    intro z hz v j hzj
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exfalso; apply hz.2; rw [hzj, pow_zero, mul_one]; exact unitU v
    · exact hj
  refine ⟨m, n, pos y hy w m hyK, pos x hx u n hxK, ?_⟩
  have hW := congrArg Subtype.val w.mul_inv
  rw [MulMemClass.coe_mul, OneMemClass.coe_one] at hW
  have heq : x ^ m / y ^ n = ((u : O) : K) ^ m * (((w⁻¹ : Oˣ) : O) : K) ^ n := by
    rw [div_eq_iff (pow_ne_zero _ hy0), hxK, hyK]
    have hW' : (((w : O) : K) * (((w⁻¹ : Oˣ) : O) : K)) ^ n = 1 := by rw [hW, one_pow]
    linear_combination (-(((u : O) : K) ^ m * (ϖ : K) ^ (n * m))) * hW'
  rw [heq]
  exact isUnitIn_mul (isUnitIn_pow (unitU u) m) (isUnitIn_pow (unitU w⁻¹) n)

theorem sum_mem_nonUnitsIn {O : Subalgebra k K} (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, f i ∈ nonUnitsIn O) : ∑ i ∈ s, f i ∈ nonUnitsIn O :=
  Finset.sum_induction f (· ∈ nonUnitsIn O) (fun _ _ => add_mem_nonUnitsIn hv) ⟨zero_mem _, fun h => h.2.1 rfl⟩ h

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HeightTwoValuation
