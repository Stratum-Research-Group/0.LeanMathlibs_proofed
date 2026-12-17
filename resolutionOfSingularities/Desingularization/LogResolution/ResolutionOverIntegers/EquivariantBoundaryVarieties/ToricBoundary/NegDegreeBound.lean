import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.CoactionInclusion
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (G : TorusGrading k K j)

theorem negDegreeBound_zero : negDegreeBound G (0 : HomogeneousDirectSum G) = 0 := by classical simp [negDegreeBound]

theorem negDegreeBound_coeff_le_sum (q0 : MvPolynomial (Fin j) (HomogeneousDirectSum G)) (m : Fin j →₀ ℕ) :
    negDegreeBound G (q0.coeff m) ≤ ∑ m' ∈ q0.support, negDegreeBound G (q0.coeff m') := by
  by_cases hm : m ∈ q0.support
  · exact Finset.single_le_sum (f := fun m' => negDegreeBound G (q0.coeff m')) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.1 hm, negDegreeBound_zero]; exact Nat.zero_le _

theorem laurentMonomial_expToDegree (m : Fin j →₀ ℕ) : (laurentMonomial (expToDegree m) : RationalFunctionField K j) = ∏ i, torusVar i ^ m i := by
  simp [laurentMonomial, expToDegree, zpow_natCast]

theorem eq_zero_of_eval₂_coaction_homogeneousDirectSum (q0 : MvPolynomial (Fin j) (HomogeneousDirectSum G)) (h : q0.eval₂ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.coaction G) torusVar = 0) : q0 = 0 := by
  classical
  set M := ∑ m ∈ q0.support, negDegreeBound G (q0.coeff m) with hM
  have hb : ∀ m, ∀ l ∈ (q0.coeff m).support, ∀ i, -(M : ℤ) ≤ l i := fun m l hl i => by
    have h1 := negDegreeBound_coeff_le_sum G q0 m; have h2 := neg_negDegreeBound_le G _ hl i; omega
  choose p hp1 hp2 _ using fun m => exists_polynomial_coaction_eq G (q0.coeff m) M (hb m)
  have hP : ∑ m ∈ q0.support, p m * MvPolynomial.monomial m 1 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j)
    rw [map_zero, map_sum]
    have e : ∀ m, algebraMap _ (RationalFunctionField K j) (p m * MvPolynomial.monomial m 1) =
        laurentMonomial (constDegree M) * (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.coaction G (q0.coeff m) * ∏ i, torusVar i ^ m i) := by
      intro m
      rw [map_mul, hp1, algebraMap_monomial, C_1, map_one, one_mul, laurentMonomial_expToDegree]; ring
    simp_rw [e]
    rw [← Finset.mul_sum, ← eval₂_eq', h, mul_zero]
  have hc : ∀ m l, ((q0.coeff m l : G.pc l) : K) = 0 := by
    intro m0 l
    by_cases hm : m0 ∈ q0.support
    swap
    · rw [notMem_support_iff.1 hm]; rfl
    by_cases hl : l ∈ (q0.coeff m0).support
    swap
    · rw [DFinsupp.notMem_support_iff.1 hl]; rfl
    have hn : ∀ i, 0 ≤ (l + (constDegree M : Fin j → ℤ)) i := fun i => by
      have := hb m0 l hl i; simp only [Pi.add_apply, constDegree]; omega
    set n := degreeToExp (l + constDegree M) + m0 with hn'
    have hcoef := congrArg (coeff n) hP
    rw [MvPolynomial.coeff_zero_apply, coeff_sum] at hcoef
    simp only [coeff_mul_monomial', mul_one] at hcoef
    rw [← Finset.sum_filter] at hcoef
    simp only [hp2] at hcoef
    have hinj : Set.InjOn (fun m => expToDegree (n - m) - (constDegree M : Fin j → ℤ)) ↑(q0.support.filter (· ≤ n)) := by
      intro a ha b hb' e
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb'
      have e2 : n - a = n - b := expToDegree_inj (by simpa using e)
      rw [← tsub_tsub_cancel_of_le ha.2, e2, tsub_tsub_cancel_of_le hb'.2]
    have := eq_zero_of_sum_eq_zero_of_mem_piece G (q0.support.filter (· ≤ n)) (fun m => expToDegree (n - m) - constDegree M)
      (fun m => ((q0.coeff m (expToDegree (n - m) - constDegree M) : G.pc _) : K)) hinj (fun m _ => Subtype.property _) hcoef m0
      (by simp only [Finset.mem_filter]; exact ⟨hm, le_add_self⟩)
    have e : expToDegree (n - m0) - (constDegree M : Fin j → ℤ) = l := by
      rw [hn', add_tsub_cancel_right, expToDegree_degreeToExp hn, add_sub_cancel_right]
    simp only at this
    rw [e] at this
    exact this
  ext m l
  rw [MvPolynomial.coeff_zero_apply, hc m l]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
