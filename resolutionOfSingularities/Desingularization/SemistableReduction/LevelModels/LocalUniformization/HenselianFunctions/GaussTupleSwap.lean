import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleRestriction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_adjoinParams_swap {F : IntermediateField k Ω} {N m : ℕ} {a : Fin N → Ω} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (h1 : IsGaussTuple (normValuation Ω) F.val a 1) (h2 : IsGaussTuple (normValuation Ω) (adjoinParams F a).val b r) :
    IsGaussTuple (normValuation Ω) (adjoinParams F b).val a 1 := by
  classical
  refine ⟨h1.1, fun p d => ?_⟩
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
  set S := p.support
  by_cases hd : d ∉ S
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  push Not at hd
  have hrep : ∀ e, ∃ R Sd : MvPolynomial (Fin m) F, ((p.coeff e : adjoinParams F b) : Ω) = aeval b R / aeval b Sd :=
    fun e => exists_eq_aeval_div_of_mem_adjoinParams b (p.coeff e).2
  choose R Sd hrs using hrep
  have hs0 : ∀ e ∈ S, aeval b (Sd e) ≠ 0 := by
    intro e he h
    apply MvPolynomial.mem_support_iff.1 he
    apply Subtype.ext; rw [hrs e, h, div_zero]; rfl
  let P : (Fin N →₀ ℕ) → MvPolynomial (Fin m) F := fun e => R e * ∏ e' ∈ S.erase e, Sd e'
  let D : Ω := ∏ e ∈ S, aeval b (Sd e)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 hs0
  have hP : ∀ e ∈ S, aeval b (P e) = D * ((p.coeff e : adjoinParams F b) : Ω) := by
    intro e he
    simp only [P, D, map_mul, map_prod]
    rw [hrs e, ← Finset.mul_prod_erase S _ he]
    field_simp [hs0 e he]
  set E := MvPolynomial.eval₂ ((adjoinParams F b).val : adjoinParams F b →+* Ω) a p with hE
  have hDe : D * E = ∑ e ∈ S, aeval b (P e) * ∏ i, a i ^ e i := by
    rw [hE, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hP e he, mul_assoc]; rfl
  let T : Finset (Fin m →₀ ℕ) := S.biUnion fun e => (P e).support
  have hT : ∀ e ∈ S, (P e).support ⊆ T := fun e he => Finset.subset_biUnion_of_mem (fun e => (P e).support) he
  let α : (Fin m →₀ ℕ) → Ω := fun j => ∑ e ∈ S, (((P e).coeff j : F) : Ω) * ∏ i, a i ^ e i
  have hα : ∀ j, α j ∈ adjoinParams F a := fun j => MonomialSumsInAdjoinParams.sum_mul_prod_pow_mem_adjoinParams F a S (fun e => (P e).coeff j)
  have haev : ∀ e ∈ S, aeval b (P e) = ∑ j ∈ T, (((P e).coeff j : F) : Ω) * ∏ l, b l ^ j l := by
    intro e he
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_subset (hT e he) fun j _ hj => ?_
    rw [MvPolynomial.notMem_support_iff.1 hj]; simp
  have hsum : D * E = ∑ j ∈ T, α j * ∏ l, b l ^ j l := by
    rw [hDe]; simp only [α, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [haev e he, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hb2 : ∀ j ∈ T, normValuation Ω (α j) * ∏ l, r l ^ j l ≤ normValuation Ω (D * E) := by
    intro j hj
    let q : MvPolynomial (Fin m) (adjoinParams F a) := ∑ j' ∈ T, MvPolynomial.monomial j' ⟨α j', hα j'⟩
    have hq := h2.2 q j
    rw [MonomialSumsInAdjoinParams.coeff_sum_monomial T _ hj, MonomialSumsInAdjoinParams.eval₂_sum_monomial, ← hsum] at hq
    exact hq
  have hb1 : ∀ j, normValuation Ω (((P d).coeff j : F) : Ω) ≤ normValuation Ω (α j) := by
    intro j
    have h := h1.2 (∑ e ∈ S, MvPolynomial.monomial e ((P e).coeff j)) d
    rw [MonomialSumsInAdjoinParams.coeff_sum_monomial S _ hd, MonomialSumsInAdjoinParams.eval₂_sum_monomial] at h
    simpa using h
  have hu : ∀ l, normValuation Ω (b l) = r l := h2.1
  have hMulCoeffLe : normValuation Ω D * normValuation Ω ((p.coeff d : adjoinParams F b) : Ω) ≤ normValuation Ω D * normValuation Ω E := by
    rw [← map_mul, ← map_mul, ← hP d hd, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Valuation.map_sum_le _ fun j hj => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, hu, IntermediateField.algebraMap_apply]
    exact (mul_le_mul_of_nonneg_right (hb1 j) zero_le).trans (hb2 j (hT d hd hj))
  have hpos : 0 < normValuation Ω D := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hD)
  exact le_of_mul_le_mul_left hMulCoeffLe hpos

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
