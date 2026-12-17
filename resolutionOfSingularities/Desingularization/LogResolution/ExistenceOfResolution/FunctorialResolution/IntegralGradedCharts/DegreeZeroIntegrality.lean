import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.GradedIntegralClosure
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.DegreeZeroIntegrality
universe u

section

open Polynomial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.mem_range_of_isIntegral_of_fraction {G R : Type u} [CommRing G] [IsDomain G] [IsIntegrallyClosed G] [CommRing R]
    (φ : G →+* R) (hφ : Function.Injective φ) {r : R} {P : G[X]} (hP : P.Monic) (hPr : P.eval₂ φ r = 0)
    {a c : G} (hc : φ c ∈ nonZeroDivisors R) (hac : r * φ c = φ a) : ∃ t, φ t = r := by
  rcases eq_or_ne c 0 with rfl | hc0
  · refine ⟨0, ?_⟩
    have h0 : ∀ x : R, x = 0 := fun x => by
      have := (mem_nonZeroDivisors_iff_right.mp hc) x (by rw [map_zero, mul_zero])
      exact this
    rw [h0 r, h0 (φ 0)]
  let K := FractionRing G
  let x : K := algebraMap G K a / algebraMap G K c
  have hcK : algebraMap G K c ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap G K)]
    exact fun h => hc0 (IsFractionRing.injective G K h)
  have hx : IsIntegral G x := by
    refine ⟨P, hP, ?_⟩
    have h1 : eval₂ φ (φ a) (scaleRoots P c) = 0 := by
      rw [← hac, mul_comm]
      exact scaleRoots_eval₂_eq_zero φ hPr
    have h2 : (scaleRoots P c).eval a = 0 := hφ (by rw [← eval₂_at_apply, h1, map_zero])
    have h3 := scaleRoots_eval₂_mul (p := P) (algebraMap G K) x c
    have h4 : algebraMap G K c * x = algebraMap G K a := mul_div_cancel₀ _ hcK
    rw [h4, eval₂_at_apply, h2, map_zero] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero _ hcK)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have htc : t * c = a := by
    apply IsFractionRing.injective G K
    rw [map_mul, ht]
    exact div_mul_cancel₀ _ hcK
  refine ⟨t, ?_⟩
  have : (φ t - r) * φ c = 0 := by rw [sub_mul, ← map_mul, htc, hac, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hc) _ this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.mem_degree_zero_of_isIntegral {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsReduced S] (𝒜 : ℤ → AddSubgroup S)
    [GradedRing 𝒜] (hR : ∀ r, algebraMap R S r ∈ 𝒜 0) {s : S} (hs : IsIntegral R s) : s ∈ 𝒜 0 := by
  classical
  have hcomp : ∀ m : ℤ, m ≠ 0 → GradedRing.proj 𝒜 m s = 0 := by
    intro m hm
    have hgr : ∀ (r : R) (k : ℤ), ∃ r' : R, algebraMap R S r' = (DirectSum.decompose 𝒜 (algebraMap R S r) k : S) := by
      intro r k
      by_cases hk : k = 0
      · subst hk; exact ⟨r, (DirectSum.decompose_of_mem_same 𝒜 (hR r)).symm⟩
      · exact ⟨0, by rw [map_zero, DirectSum.decompose_of_mem_ne 𝒜 (hR r) (Ne.symm hk)]⟩
    have hi := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.integral_closure_graded R S 𝒜 hgr s hs m
    rw [← GradedRing.proj_apply] at hi
    set y := GradedRing.proj 𝒜 m s with hy_def
    have hy : y ∈ 𝒜 m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 s m
    obtain ⟨P, hPm, hPy⟩ := hi
    have key : GradedRing.proj 𝒜 (P.natDegree • m) (eval₂ (algebraMap R S) y P) = y ^ P.natDegree := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ, map_add, map_sum, hPm.coeff_natDegree, map_one, one_mul,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 (SetLike.pow_mem_graded _ hy), if_pos rfl]
      rw [Finset.sum_eq_zero, zero_add]
      intro i hi'
      have hmem := SetLike.mul_mem_graded (hR (P.coeff i)) (SetLike.pow_mem_graded i hy)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 hmem, if_neg]
      intro h
      rw [nsmul_eq_mul, nsmul_eq_mul, zero_add] at h
      have h2 := mul_right_cancel₀ hm h
      have := Finset.mem_range.mp hi'
      omega
    rw [hPy, map_zero] at key
    exact (IsNilpotent.eq_zero ⟨_, key.symm⟩)
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒜 s]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  by_cases hi : i = 0
  · subst hi; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 s 0
  · rw [hcomp i hi]; exact zero_mem _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.DegreeZeroIntegrality
