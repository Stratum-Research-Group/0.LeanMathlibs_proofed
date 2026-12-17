import Desingularization.LogResolution.StableChartRefinement.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization

namespace ExistsScaledCoeffUnitOfMonomialWitness
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def IsPrincipalUnit (P : PowerSeries Ω) : Prop :=
  PowerSeries.constantCoeff P = 1 ∧ ∀ n, 0 < n → ‖PowerSeries.coeff n P‖ < 1

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem IsPrincipalUnit.norm_coeff_le_one {P : PowerSeries Ω} (hP : IsPrincipalUnit P) (n : ℕ) : ‖PowerSeries.coeff n P‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hP.1, norm_one]
  · exact (hP.2 n hn).le

theorem isPrincipalUnit_one : IsPrincipalUnit (1 : PowerSeries Ω) := by
  refine ⟨map_one _, fun n hn => ?_⟩
  rw [PowerSeries.coeff_one, if_neg hn.ne']
  simp

theorem IsPrincipalUnit.mul {P Q : PowerSeries Ω} (hP : IsPrincipalUnit P) (hQ : IsPrincipalUnit Q) : IsPrincipalUnit (P * Q) := by
  refine ⟨by rw [map_mul, hP.1, hQ.1, one_mul], fun n hn => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos p.1 with h0 | h0
  · have : 0 < p.2 := by omega
    rw [mul_comm]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hQ.2 _ this) (hP.norm_coeff_le_one _)
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hP.2 _ h0) (hQ.norm_coeff_le_one _)

def principalUnitSubmonoid : Submonoid (PowerSeries Ω) where
  carrier := {P | IsPrincipalUnit P}
  one_mem' := isPrincipalUnit_one
  mul_mem' := fun ha hb => IsPrincipalUnit.mul ha hb

theorem IsPrincipalUnit.of_mul {F A : PowerSeries Ω} (hFA : IsPrincipalUnit (F * A)) (hA : IsPrincipalUnit A) : IsPrincipalUnit F := by
  have h0 : PowerSeries.constantCoeff F = 1 := by
    have := hFA.1
    rwa [map_mul, hA.1, mul_one] at this
  refine ⟨h0, fun n hn => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hc := PowerSeries.coeff_mul n F A
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j A),
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA.1,
      mul_one] at hc
    have hrest : ‖∑ i ∈ Finset.range n, PowerSeries.coeff i F * PowerSeries.coeff (n - i) A‖ < 1 := by
      refine norm_sum_lt_one _ _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      have hFi : ‖PowerSeries.coeff i F‖ ≤ 1 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, norm_one]
        · exact (ih i hi hi0).le
      rw [mul_comm]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hA.2 _ (by omega)) hFi
    have : PowerSeries.coeff n F = PowerSeries.coeff n (F * A) +
        -(∑ i ∈ Finset.range n, PowerSeries.coeff i F * PowerSeries.coeff (n - i) A) := by
      rw [hc]; ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hFA.2 n hn) (by rwa [norm_neg]))

end ExistsScaledCoeffUnitOfMonomialWitness

namespace ExistsScaledCoeffUnitOfMonomialWitness
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : ‖y‖ ≤ 1 := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, _, hh, rfl⟩ := hy'
  have h1 : ‖g‖₊ ≤ 1 := hB.2.1 g hg
  have h2 : ‖h‖₊ = 1 := hh
  have h2' : ‖h‖ = 1 := by rw [← coe_nnnorm, h2, NNReal.coe_one]
  rw [norm_div, h2', div_one]
  exact_mod_cast h1

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : y ∈ L := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, hhB, _, rfl⟩ := hy'
  exact (hB.2.2 _).2 ⟨g, hg, h, hhB, rfl⟩

noncomputable def rescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) : L →+* PowerSeries Ω :=
  (PowerSeries.rescale z).comp ((PowerSeries.map L.val.toRingHom).comp A.τ.toRingHom)

theorem coeff_rescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) (n : ℕ) :
    PowerSeries.coeff n (rescaledExpansion A z g) = z ^ n * A.coeff n g := by
  simp [rescaledExpansion, PowerSeries.coeff_rescale, PowerSeries.coeff_map, FormalFlow.coeff, axisCoeff]

theorem coeff_zero_rescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) :
    PowerSeries.coeff 0 (rescaledExpansion A z g) = g := by
  rw [coeff_rescaledExpansion, pow_zero, one_mul, FormalFlow.coeff, axisCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    A.τ0]

noncomputable def normalizedRescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) : L →* PowerSeries Ω where
  toFun g := PowerSeries.C (R := Ω) ((g : Ω)⁻¹) * rescaledExpansion A z g
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul]
    push_cast
    rw [mul_inv, map_mul]
    ring

theorem coeff_normalizedRescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) (n : ℕ) :
    PowerSeries.coeff n (normalizedRescaledExpansion A z g) = (g : Ω)⁻¹ * (z ^ n * A.coeff n g) := by
  show PowerSeries.coeff n (PowerSeries.C (R := Ω) ((g : Ω)⁻¹) * rescaledExpansion A z g) = _
  rw [PowerSeries.coeff_C_mul, coeff_rescaledExpansion]

theorem isPrincipalUnit_normalizedRescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) (hg0 : (g : Ω) ≠ 0)
    (hlt : ∀ n, 0 < n → ‖z ^ n * A.coeff n g‖ < ‖(g : Ω)‖) : IsPrincipalUnit (normalizedRescaledExpansion A z g) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_normalizedRescaledExpansion, pow_zero, one_mul]
    have := coeff_zero_rescaledExpansion A z g
    rw [coeff_rescaledExpansion, pow_zero, one_mul] at this
    rw [this, inv_mul_cancel₀ hg0]
  · rw [coeff_normalizedRescaledExpansion, norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 hg0), mul_one]
    exact hlt n hn

theorem zpow_mul_pow_toNat_neg {x : Ω} (hx : x ≠ 0) (a : ℤ) : x ^ a * x ^ (-a).toNat = x ^ a.toNat := by
  have h : x ^ a = x ^ a.toNat / x ^ (-a).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hx, Int.toNat_sub_toNat_neg]
  rw [h, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

end ExistsScaledCoeffUnitOfMonomialWitness

open Desingularization.LogResolution.PushedBall.ExistsScaledCoeffUnitOfMonomialWitness in
theorem existsScaledCoeffUnitOfMonomialWitness {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] : ExistsScaledCoeffUnitOfMonomialWitness k Ω := by
  intro _ L A C z hα f e he hf _ hnorm
  by_contra hβ
  have hR : ∀ g : L, (g : Ω) ∈ C.R → ∀ n, 0 < n → ‖z ^ n * A.coeff n g‖ < 1 := by
    intro g hg n hn
    exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.1 g hg n)) fun h1 => hβ ⟨g, n, hn, Or.inl ⟨hg, h1⟩⟩
  have hX : ∀ i (g : L), (g : Ω) = C.x i → ∀ n, 0 < n → ‖z ^ n * A.coeff n g / C.x i‖ < 1 := by
    intro i g hg n hn
    exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.2 i g hg n)) fun h1 => hβ ⟨g, n, hn, Or.inr ⟨i, hg, h1⟩⟩
  obtain ⟨u, huR, hu1, a, hfa⟩ := hf
  have hu1' : ‖u‖ = 1 := by
    have h : ‖u‖₊ = 1 := hu1
    rw [← coe_nnnorm, h, NNReal.coe_one]
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1'
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  let uL : L := ⟨u, mem_of_mem_centerRing C huR⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  have hf0 : (f : Ω) ≠ 0 := by
    rw [hfa]
    exact mul_ne_zero hu0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i))
  have heq : f * ∏ i, xL i ^ (-a i).toNat = uL * ∏ i, xL i ^ (a i).toNat := by
    apply Subtype.ext
    push_cast
    rw [hfa, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => zpow_mul_pow_toNat_neg (hx0 i) (a i))
  have hgu : IsPrincipalUnit (normalizedRescaledExpansion A z uL) := isPrincipalUnit_normalizedRescaledExpansion A z uL hu0 fun n hn => by
    show ‖z ^ n * A.coeff n uL‖ < ‖u‖
    rw [hu1']
    exact hR uL huR n hn
  have hgx : ∀ i, IsPrincipalUnit (normalizedRescaledExpansion A z (xL i)) := fun i => isPrincipalUnit_normalizedRescaledExpansion A z (xL i) (hx0 i) fun n hn => by
    have := hX i (xL i) rfl n hn
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hx0 i))] at this
    exact this
  have hprod : ∀ m : Fin C.r → ℕ, IsPrincipalUnit (∏ i, normalizedRescaledExpansion A z (xL i) ^ m i) := fun m =>
    Submonoid.prod_mem (principalUnitSubmonoid (Ω := Ω)) fun i _ => Submonoid.pow_mem (principalUnitSubmonoid (Ω := Ω)) (hgx i) _
  have hN := congrArg (normalizedRescaledExpansion A z) heq
  simp only [map_mul, map_prod, map_pow] at hN
  have hf' : IsPrincipalUnit (normalizedRescaledExpansion A z f) := IsPrincipalUnit.of_mul (hN ▸ hgu.mul (hprod _)) (hprod _)
  have := hf'.2 e he
  rw [coeff_normalizedRescaledExpansion, norm_mul, norm_inv, hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hf0)] at this
  exact lt_irrefl _ this

end Desingularization.LogResolution.PushedBall
