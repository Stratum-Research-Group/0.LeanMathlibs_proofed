import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ConstantPresentationOverZMod
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PBasisExamples

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasisOfRing_congr {A : Type*} [CommRing A] {d : ℕ} {t t' : Fin d → A} (ht : IsPBasisOfRing p t) (h : ∀ i, t i = t' i) :
    IsPBasisOfRing p t' := by
  have : t = t' := funext h
  exact this ▸ ht

theorem map_monomial {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {d : ℕ} (t : Fin d → A) (α : Fin d → Fin p) :
    f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => f (t i)) α := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, map_prod, map_pow]

theorem isPBasisOfRing_algebraMap_fractionRing {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {d : ℕ} {t : Fin d → A} (ht : IsPBasisOfRing p t) : IsPBasisOfRing p (fun i => algebraMap A K (t i)) := by
  classical
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  intro f
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) f
  have hb0 : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc, -⟩ := ht (a * b ^ (p - 1))
  refine ⟨fun α => algebraMap A K (c α) / algebraMap A K b, ?_, ?_⟩
  · have hb' : algebraMap A K b * (algebraMap A K b)⁻¹ = 1 := mul_inv_cancel₀ hb0
    have hbp : algebraMap A K b ^ p = algebraMap A K b ^ (p - 1) * algebraMap A K b := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    have e1 : algebraMap A K a / algebraMap A K b = algebraMap A K (a * b ^ (p - 1)) / algebraMap A K b ^ p := by
      rw [map_mul, map_pow, eq_div_iff (pow_ne_zero _ hb0), hbp]
      linear_combination (algebraMap A K a * algebraMap A K b ^ (p - 1)) * hb'
    rw [e1, hc, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, map_monomial, div_pow, div_mul_eq_mul_div]
  · intro c' hc'
    obtain ⟨⟨m, hm⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
      (Finset.univ.image c')
    have hm0 : algebraMap A K m ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hm
    choose e he using fun α => hint (c' α) (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    have he' : ∀ α, algebraMap A K (e α) = algebraMap A K m * c' α := fun α => by
      rw [he α, Algebra.smul_def]
    have key : ∀ α, c' α = algebraMap A K (c α) / algebraMap A K b := by
      have h1 : algebraMap A K (∑ α, (b * e α) ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) = algebraMap A K (∑ α, (m * c α) ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) := by
        have hL : algebraMap A K (∑ α, (b * e α) ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) =
            (algebraMap A K b * algebraMap A K m) ^ p * (algebraMap A K a / algebraMap A K b) := by
          rw [hc', map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, map_pow, map_mul, he', map_monomial]; ring
        have hR : algebraMap A K (∑ α, (m * c α) ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) =
            (algebraMap A K b * algebraMap A K m) ^ p * (algebraMap A K a / algebraMap A K b) := by
          have hs : ∑ α, (m * c α) ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α = m ^ p * (a * b ^ (p - 1)) := by
            rw [hc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            ring
          have hb' : algebraMap A K b * (algebraMap A K b)⁻¹ = 1 := mul_inv_cancel₀ hb0
          have hbp : algebraMap A K b ^ p = algebraMap A K b ^ (p - 1) * algebraMap A K b := by
            rw [← pow_succ, Nat.sub_add_cancel hp1]
          rw [hs, map_mul, map_pow, map_mul, map_pow, mul_pow, hbp, div_eq_mul_inv]
          linear_combination (-(algebraMap A K b ^ (p - 1) * algebraMap A K m ^ p * algebraMap A K a)) * hb'
        rw [hL, hR]
      have h2 := (ht (∑ α, (m * c α) ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α)).unique
        (IsFractionRing.injective A K h1).symm rfl
      intro α
      have h3 := congrFun h2 α
      have h4 : algebraMap A K b * (algebraMap A K m * c' α) = algebraMap A K m * algebraMap A K (c α) := by
        rw [← he', ← map_mul, ← map_mul, h3]
      rw [eq_div_iff hb0]
      apply mul_left_cancel₀ hm0
      linear_combination h4
    funext α
    exact key α

theorem frobenius_finite_of_isPBasisOfRing {K : Type*} [Field K] [CharP K p] {d : ℕ} {t : Fin d → K} (ht : IsPBasisOfRing p t) :
    (frobenius K p).Finite := by
  classical
  unfold RingHom.Finite
  refine (@Module.finite_def K K _ _ (frobenius K p).toAlgebra.toModule).2 ⟨Finset.univ.image (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (p := p) t), ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨c, hc, -⟩ := ht x
  rw [hc]
  refine Submodule.sum_mem _ fun α _ => ?_
  letI : Module K K := (frobenius K p).toAlgebra.toModule
  exact Submodule.smul_mem _ (c α)
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ α))))

section
variable (p)

abbrev PolynomialRingOneVar := MvPolynomial (Fin 1) (ZMod p)

abbrev RationalFunctionField := FractionRing (PolynomialRingOneVar p)

noncomputable def rationalFunctionVar : RationalFunctionField p := algebraMap (PolynomialRingOneVar p) (RationalFunctionField p) (MvPolynomial.X 0)

instance instCharPRationalFunctionField : CharP (RationalFunctionField p) p := charP_of_injective_algebraMap (IsFractionRing.injective (PolynomialRingOneVar p) (RationalFunctionField p)) p

theorem isPBasisOfRing_rationalFunctionVar : IsPBasisOfRing p (![rationalFunctionVar p] : Fin 1 → RationalFunctionField p) := by
  have h1 := PBasisPair.isPBasisOfRing_mvPolynomial (p := p) (N := 1) (isPBasisRing_zmod_empty p ![])
  have h2 := isPBasisOfRing_algebraMap_fractionRing (K := RationalFunctionField p) h1
  refine isPBasisOfRing_congr h2 ?_
  intro i
  fin_cases i
  rfl

instance instFFiniteCharPosRationalFunctionField : Desingularization.LogResolution.FFiniteCharPos (RationalFunctionField p) := by
  haveI : Desingularization.LogResolution.FrobeniusFinite (RationalFunctionField p) := (Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius (RationalFunctionField p) p).2 (frobenius_finite_of_isPBasisOfRing (isPBasisOfRing_rationalFunctionVar p))
  exact Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite (RationalFunctionField p) p

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PBasisExamples
