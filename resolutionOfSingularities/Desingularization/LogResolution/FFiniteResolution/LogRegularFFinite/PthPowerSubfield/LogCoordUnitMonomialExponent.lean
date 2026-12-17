import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ExponentSubmonoid
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

universe u

theorem logCoordUnitMonomialExponentZero_of_logCoordPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : LogCoordPBasisTaylorIntegral k) : LogCoordUnitMonomialExponentZero k := by
  intro K _ _ π R hR C a ha
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  obtain ⟨hgen, hpb, -⟩ := hA K π R hR C
  have ht0 := ne_zero_of_isPBasis hpb
  by_contra h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hrep := isSumOfPowMulMonomials_of_mem_closure ht0 R.toSubring (exponentSubmonoid C.Q C.c C.d) _
    (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators (R : Set K) C.e C.Q C.y C.W (ringExpChar K) x hx).imp_left
      fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
    (fun x hx => hgen (Subalgebra.mem_toSubring.1 hx)) (a i).natAbs (laurentMonomial C.e a) ha.1
  obtain ⟨s, hs, hsum⟩ := hrep
  have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb (a i).natAbs s (Sum.elim a 0) (by rw [intMonomial_logCoordinates_sumElim_zero]; exact hsum)
  have hyR : ∀ j, C.y j ∈ R := fun j => by
    have : C.y j ∈ Desingularization.LogRegularModels.nonUnits R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact this.1
  have hN : intMonomial (logCoordinates C.e C.y C.W) (Sum.elim a 0) ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [hcl, C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
    refine multiset_sum_mem _ fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    have hzf := Multiset.mem_filter.1 hz
    obtain ⟨hz1, hzQ, hzpos⟩ := hs z hzf.1
    have hne : (fun i => z.2 (Sum.inl i)) ≠ 0 := by
      intro h
      have e := hzf.2 (Sum.inl i)
      rw [show z.2 (Sum.inl i) = 0 from congrFun h i, Sum.elim_inl, zero_sub, dvd_neg] at e
      refine hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e ?_)
      rw [Int.natAbs_natCast]; exact Nat.lt_pow_self hprime.one_lt
    have hm : laurentMonomial C.e (fun i => z.2 (Sum.inl i)) ∈ Submodule.span R
        ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) :=
      Submodule.subset_span (Or.inl ⟨_, hzQ, hne, rfl⟩)
    have hrest := prod_pow_mem_of_nonneg R C.y C.W hyR C.res.1 z.2 hzpos
    have := Submodule.smul_mem _ (⟨z.1 ^ ringExpChar K ^ (a i).natAbs * _, R.mul_mem (R.pow_mem hz1 _) hrest⟩ : R) hm
    simp only [powMulMonomial]; rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod]
    convert this using 1
    rw [Subalgebra.smul_def]; ring
  exact hN.2 (by rw [intMonomial_logCoordinates_sumElim_zero]; exact ha)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
