import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LogLiftAtBoundaryPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

theorem generator_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) {A : Type u}
    [CommRing A] [Nontrivial A] {X : A} (E : ChartOfAffine C A (Ideal.span {X})) : X ≠ 0 := by
  intro hX0
  subst hX0
  have hbot : Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial} = ⊥ := by
    rw [← E.hπ, Ideal.map_span, Set.image_singleton, map_zero, Ideal.span_singleton_eq_bot]
  rw [Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hbot
  obtain ⟨c, hc⟩ := hbot
  rw [definingEquation_eq] at hc
  have h1 : C.monomial * (1 + c * C.g) = c * (p : S) := by linear_combination -hc
  have hpcc : (p : S) ∈ C.completionIdeal := Ideal.subset_span (Set.mem_insert _ _)
  have hxcc : C.monomial ∈ C.completionIdeal := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hreg : IsSMulRegular (S ⧸ PBasisCoefficients.primeCoordinateIdeal C ∅) (Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C ∅) C.monomial) := by
    rw [StrictLogChart.monomial, map_prod]
    refine Finset.prod_induction _ (fun x => IsSMulRegular (S ⧸ PBasisCoefficients.primeCoordinateIdeal C ∅) x) (fun a b ha hb => ha.mul hb)
      (IsSMulRegular.one (M := S ⧸ PBasisCoefficients.primeCoordinateIdeal C ∅)) (fun i _ => ?_)
    rw [map_pow]; exact (PBasisCoefficients.isSMulRegular_coord_quotient_primeCoordinateIdeal C ∅ (i := i) (by simp)).pow _
  have hpx : Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C ∅) (p : S) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have h2 : Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C ∅) (1 + c * C.g) = 0 := by
    apply hreg
    simp only [smul_eq_mul, mul_zero]
    rw [← map_mul, h1, map_mul, hpx, mul_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem] at h2
  simp only [PBasisCoefficients.primeCoordinateIdeal, Finset.coe_empty, Set.image_empty, Ideal.span_empty, sup_bot_eq] at h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h2
  have hcg : IsUnit (c * C.g) := by
    have h3 := (Ideal.mem_jacobson_bot.1 (completionIdeal_le_jacobson_bot C hpcc)) (-d)
    have e : c * C.g = -((p : S) * -d + 1) := by linear_combination -hd
    rw [e]; exact h3.neg
  have hcU : IsUnit c := isUnit_of_mul_isUnit_left hcg
  have hpx' : (p : S) ∈ Ideal.span {C.monomial} := by
    refine (Ideal.unit_mul_mem_iff_mem _ hcU).1 ?_
    rw [← h1]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have htU : ∀ l ∈ C.xs, IsUnit (C.coord l) := by
    intro l hl
    have hdvd : C.coord l ∣ C.monomial :=
      (dvd_pow_self _ (by have := C.α_pos l hl; omega)).trans (Finset.dvd_prod_of_mem (fun i => C.coord i ^ C.α i)
        (Finset.mem_univ l))
    have hpl : (p : S) * 1 ∈ Ideal.span {C.coord l} := by
      rw [mul_one]; exact (Ideal.span_singleton_le_span_singleton.2 hdvd) hpx'
    have h1l := mem_span_coord_of_natCast_mul_mem C l hpl
    exact Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1l)
  have hxU : IsUnit C.monomial := by
    rw [StrictLogChart.monomial]
    refine IsUnit.prod_iff.2 fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · exact (htU i hi).pow _
    · rw [C.α_zero i hi, pow_zero]; exact isUnit_one
  have h0 := (Ideal.mem_jacobson_bot.1 (completionIdeal_le_jacobson_bot C hxcc)) (-(↑hxU.unit⁻¹ : S))
  rw [mul_neg, IsUnit.mul_val_inv, neg_add_cancel] at h0
  have h01 : (0 : S) = 1 := isUnit_zero_iff.1 h0
  have hι : E.ι 1 = Ideal.Quotient.mk _ (C.monomial ^ 1 * 0) := by rw [map_one, mul_zero, h01, map_one]
  have := (E.modπ 1).2 1 ⟨0, hι⟩
  rw [pow_one, Ideal.mem_span_singleton, zero_dvd_iff] at this
  exact one_ne_zero this

theorem mul_prod_pow_ite_sub_one {M : Type*} [CommMonoid M] {n : ℕ} (z : Fin n → M) (α : Fin n → ℕ) (l0 : Fin n)
    (h : 1 ≤ α l0) : z l0 * ∏ l, z l ^ (if l = l0 then α l - 1 else α l) = ∏ l, z l ^ α l := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l0),
    ← Finset.mul_prod_erase Finset.univ (fun l => z l ^ α l) (Finset.mem_univ l0), if_pos rfl, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel h]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [if_neg (Finset.ne_of_mem_erase hl)]

end LogLiftAtBoundaryPoint
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
