import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Resolution.DatumInvariant

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (u : ci.chartRing)

theorem unitRootPolynomial_monic (h : 1 ≤ ci.denominator * ci.exponent) : (ci.unitRootPolynomial u).Monic := by
  unfold BlowupChartData.unitRootPolynomial
  exact monic_X_pow_sub_C _ (by omega)

theorem unitRootPolynomial_natDegree [Nontrivial (ci.ChartAway u)] (h : 1 ≤ ci.denominator * ci.exponent) : (ci.unitRootPolynomial u).natDegree = ci.denominator * ci.exponent := by
  unfold BlowupChartData.unitRootPolynomial
  exact natDegree_X_pow_sub_C _

theorem unitRoot_pow : ci.unitRoot u ^ (ci.denominator * ci.exponent) = ci.unitRootAlgebraMap u u := by
  have h : AdjoinRoot.mk (ci.unitRootPolynomial u)
      (X ^ (ci.denominator * ci.exponent) - C (algebraMap ci.chartRing (ci.ChartAway u) u)) = 0 := AdjoinRoot.mk_self
  rw [RingHom.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

theorem isUnit_algebraMap_chartAway : IsUnit (algebraMap ci.chartRing (ci.ChartAway u) u) := IsLocalization.Away.algebraMap_isUnit u

theorem exists_unitRoot_mul_eq_one (h : 1 ≤ ci.denominator * ci.exponent) : ∃ tinv : ci.UnitRootAlgebra u, ci.unitRoot u * tinv = 1 := by
  refine ⟨ci.unitRoot u ^ (ci.denominator * ci.exponent - 1) *
    algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u) (((isUnit_algebraMap_chartAway ci u).unit⁻¹ : (ci.ChartAway u)ˣ) : ci.ChartAway u), ?_⟩
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h, unitRoot_pow]
  unfold BlowupChartData.unitRootAlgebraMap
  rw [RingHom.comp_apply, ← _root_.map_mul]
  have : algebraMap ci.chartRing (ci.ChartAway u) u * (((isUnit_algebraMap_chartAway ci u).unit⁻¹ : (ci.ChartAway u)ˣ) : ci.ChartAway u) = 1 :=
    (isUnit_algebraMap_chartAway ci u).mul_val_inv
  rw [this, _root_.map_one]

theorem algebraMap_chartAway_rootB_injective (h : 1 ≤ ci.denominator * ci.exponent) :
    Function.Injective (algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u)) := by
  rcases subsingleton_or_nontrivial (ci.ChartAway u) with hs | hs
  · exact Function.injective_of_subsingleton _
  rw [RingHom.injective_iff_map_eq_zero]
  intro a ha
  rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.mk_eq_zero] at ha
  by_contra hne
  have hC : (C a : (ci.ChartAway u)[X]) ≠ 0 := by simpa using hne
  refine (unitRootPolynomial_monic ci u h).not_dvd_of_natDegree_lt hC ?_ ha
  rw [natDegree_C, unitRootPolynomial_natDegree ci u h]
  omega

theorem exists_isPrime_comap_unitRootAlgebraMap_eq (h : 1 ≤ ci.denominator * ci.exponent) (q1 : Ideal ci.chartRing) (hq : q1.IsPrime) (hu : u ∉ q1) :
    ∃ Q : Ideal (ci.UnitRootAlgebra u), Q.IsPrime ∧ Q.comap (ci.unitRootAlgebraMap u) = q1 := by
  have hd : Disjoint ((Submonoid.powers u : Submonoid ci.chartRing) : Set ci.chartRing) (q1 : Set ci.chartRing) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime u).mpr hu
  have hq' : (q1.map (algebraMap ci.chartRing (ci.ChartAway u))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers u) (ci.ChartAway u) q1 hq hd
  have hc : (q1.map (algebraMap ci.chartRing (ci.ChartAway u))).comap (algebraMap ci.chartRing (ci.ChartAway u)) = q1 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers u) (ci.ChartAway u) hq hd
  have := (unitRootPolynomial_monic ci u h).finite_adjoinRoot
  have : Algebra.IsIntegral (ci.ChartAway u) (ci.UnitRootAlgebra u) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (q1.map (algebraMap ci.chartRing (ci.ChartAway u))) (⊥ : Ideal (ci.UnitRootAlgebra u)) (by
      intro a ha
      have : algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u) a = 0 := ha
      rw [(algebraMap_chartAway_rootB_injective ci u h).eq_iff' (_root_.map_zero _)] at this
      rw [this]
      exact Ideal.zero_mem _)
  refine ⟨Q, hQ, ?_⟩
  unfold BlowupChartData.unitRootAlgebraMap
  rw [← Ideal.comap_comap]
  change (Q.under (ci.ChartAway u)).comap (algebraMap ci.chartRing (ci.ChartAway u)) = q1
  rw [hQc, hc]

end Foliation.AllRanks.Resolution.RootExtension
