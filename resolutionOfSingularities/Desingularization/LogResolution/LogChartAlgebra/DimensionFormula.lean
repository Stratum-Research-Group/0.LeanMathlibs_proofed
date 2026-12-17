import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CommutativeAlgebra.KrullDimMvPolynomial
import Desingularization.LogResolution.LogChartAlgebra.LogCharts

namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts

universe u

namespace DimensionFormula

theorem height_add_ringKrullDim_quotient (k : Type u) [Field k] (n : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ringKrullDim A = n → ∀ (q : Ideal A) [q.IsPrime],
    (q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ q) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ _ hA q hq
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine le_antisymm (hA ▸ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.height_add_ringKrullDim_quotient_le q) ?_
  by_cases hq0 : q = ⊥
  · subst hq0
    rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A), hA]
    simp
  obtain ⟨x, hxq, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
  obtain ⟨q1, hmin, hq1q⟩ :=
    Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem q).mpr hxq)
  have hq1p : q1.IsPrime := hmin.1.1
  have hxq1 : x ∈ q1 := (Ideal.span_singleton_le_iff_mem q1).mp hmin.1.2
  have hq1b : q1 ≠ ⊥ := fun h => hx0 (by rw [h] at hxq1; exact (Submodule.mem_bot A).mp hxq1)
  have hh1 : q1.height = 1 := by
    refine le_antisymm ?_ ?_
    · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) q1 hmin
    · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      exact hq1b
  have hK := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.ringKrullDim_le_quotient_add_one_of_height_eq_one k A q1 hh1
  have hU := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.height_add_ringKrullDim_quotient_le q1
  obtain ⟨d, hd, -⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q1)
  obtain ⟨e, he, -⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q)
  rw [hA, hd] at hK
  rw [hA, hd, hh1] at hU
  have hdn : d + 1 = n := by
    have h1 : ((n : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hK
    have h2 : ((1 + d : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by exact_mod_cast hU
    have h1' : n ≤ d + 1 := by exact_mod_cast h1
    have h2' : 1 + d ≤ n := by exact_mod_cast h2
    omega
  have hq' : (q.map (Ideal.Quotient.mk q1)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hq1q
  have hIH := ih d (by omega) (A ⧸ q1) hd (q.map (Ideal.Quotient.mk q1))
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hq1q), he] at hIH
  have hHeightAddOneLe := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.height_map_quotient_add_one_le q1 q hq1b hq1q
  rw [he]
  have hIH' : (q.map (Ideal.Quotient.mk q1)).height + (e : ℕ∞) = (d : ℕ∞) := by
    exact_mod_cast hIH
  have : ((n : ℕ) : ℕ∞) ≤ q.height + (e : ℕ∞) := by
    rw [← hdn, Nat.cast_add, ← hIH', Nat.cast_one, add_right_comm]
    exact add_le_add hHeightAddOneLe le_rfl
  exact_mod_cast this

end DimensionFormula

theorem dimensionFormula_of_perfectBaseField (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : DimensionFormula k := by
  intro A _ _ _ _ n hn q hq
  obtain ⟨s, hsd, hst⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  obtain ⟨e, hed, het⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q)
  rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hst] at hn
  have hsn : s = n := by exact_mod_cast hn
  have key := DimensionFormula.height_add_ringKrullDim_quotient k s A hsd q
  rw [hed] at key
  have key' : q.height + (e : ℕ∞) = (s : ℕ∞) := by exact_mod_cast key
  have hne : q.height ≠ ⊤ := by
    intro h
    rw [h, top_add] at key'
    exact ENat.top_ne_natCast s key'
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hh] at key'
  have hsum : h + e = s := by exact_mod_cast key'
  exact ⟨h, e, hh.symm, by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, het], by omega⟩

end Desingularization.LogResolution.BirationalAlgebra.LogCharts
