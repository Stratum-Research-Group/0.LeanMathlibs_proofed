import Foliation.AllRanks.Local.Slicing.MeromorphicTransportOfInvariantFields

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem exists_polynomial_chartCoeffs {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (R'E : Subalgebra k E) (hRle : P.chart.R ≤ R'E) (z : R'E) :
    ∃ q : Polynomial R'E, q ≠ 0 ∧ q.eval z = 0 ∧ ∀ i, ((q.coeff i : R'E) : E) ∈ P.chart.R := by
  classical
  have halg : Algebra.IsAlgebraic D.K E := hP.1.satisfiesConditionsWithoutDensity.isAlgebraic
  have hAR : ∀ a ∈ D.A, a ∈ P.chart.R := fun a ha => hP.1.isOfRationalType.1.A_subset_R ⟨a, ha⟩
  have hint : IsIntegral D.K (z : E) := (halg.isAlgebraic (z : E)).isIntegral
  set p := minpoly D.K (z : E) with hp
  have hpz : Polynomial.aeval (z : E) p = 0 := minpoly.aeval _ _
  have hmon : p.Monic := minpoly.monic hint
  choose a ha b hb hb0 hab using fun i => hP.1.satisfiesConditionsWithoutDensity.K_eq_fractions _ (p.coeff i).2
  set N := p.natDegree
  set d : E := ∏ i ∈ Finset.range (N + 1), b i with hd
  have hdA : d ∈ D.A := Subalgebra.prod_mem _ (fun i _ => hb i)
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hb0 i)
  have hcA : ∀ i ∈ Finset.range (N + 1), d * (p.coeff i : E) ∈ D.A := by
    intro i hi
    have e : b i * (a i / b i) = a i := by field_simp [hb0 i]
    rw [hd, ← Finset.mul_prod_erase _ _ hi, hab i, mul_comm (b i), _root_.mul_assoc, e]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun j _ => hb j)) (ha i)
  have hcR : ∀ i ∈ Finset.range (N + 1), d * (p.coeff i : E) ∈ R'E := fun i hi => hRle (hAR _ (hcA i hi))
  let c : ℕ → R'E := fun i => if h : i ∈ Finset.range (N + 1) then ⟨d * (p.coeff i : E), hcR i h⟩ else 0
  set q : Polynomial R'E := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (c i) with hq
  have hqc : ∀ i, q.coeff i = c i := by
    intro i
    rw [hq, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp only [c, dif_neg h]
  have hcE : ∀ i, ((c i : R'E) : E) = d * (p.coeff i : E) := by
    intro i
    by_cases h : i ∈ Finset.range (N + 1)
    · simp only [c, dif_pos h]
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)
      simp only [c, dif_neg h, this, ZeroMemClass.coe_zero, MulZeroClass.mul_zero]
  have hmap : q.map (R'E.val : R'E →+* E) = Polynomial.C d * p.map (algebraMap D.K E) := by
    ext i
    rw [Polynomial.coeff_map, hqc, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    exact hcE i
  refine ⟨q, fun h0 => ?_, ?_, fun i => ?_⟩
  · have h1 := congrArg (fun q : Polynomial R'E => q.map (R'E.val : R'E →+* E)) h0
    simp only [Polynomial.map_zero] at h1
    rw [hmap] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hd0 (Polynomial.C_eq_zero.mp h2)
    · exact hmon.ne_zero (Polynomial.map_eq_zero_iff (algebraMap D.K E).injective |>.mp h2)
  · apply Subtype.ext
    have e1 : ((q.eval z : R'E) : E) = (q.map (R'E.val : R'E →+* E)).eval (z : E) := by
      rw [Polynomial.eval_map]; exact (Polynomial.eval₂_hom (R'E.val : R'E →+* E) z).symm
    have e2 : (p.map (algebraMap D.K E)).eval (z : E) = 0 := by
      rw [Polynomial.eval_map_algebraMap]; exact hpz
    rw [e1, hmap, Polynomial.eval_mul, Polynomial.eval_C, e2, MulZeroClass.mul_zero]
    rfl
  · rw [hqc]
    by_cases h : i ∈ Finset.range (N + 1)
    · simp only [c, h, dif_pos]; exact hAR _ (hcA i h)
    · simp only [c, h, dif_neg, not_false_eq_true, ZeroMemClass.coe_zero]; exact P.chart.R.zero_mem

end Foliation.AllRanks.Local.Slicing
