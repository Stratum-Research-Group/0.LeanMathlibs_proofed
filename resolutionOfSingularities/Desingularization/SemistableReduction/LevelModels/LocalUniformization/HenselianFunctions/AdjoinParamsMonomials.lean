import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionResidues
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialSumsInAdjoinParams
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem adjoinParams_single_eq_sup (K : IntermediateField k Ω) (u : Ω) : adjoinParams K ![u] = K ⊔ k⟮u⟯ := by
  simp only [adjoinParams, Matrix.range_cons, Matrix.range_empty, Set.union_empty]

theorem coeff_sum_monomial {σ R : Type*} [CommSemiring R] (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R)
    {d : σ →₀ ℕ} (hd : d ∈ S) : MvPolynomial.coeff d (∑ e ∈ S, MvPolynomial.monomial e (c e)) = c d := by
  classical
  rw [MvPolynomial.coeff_sum]; simp [MvPolynomial.coeff_monomial, hd]

theorem eval₂_sum_monomial {N : ℕ} {F : IntermediateField k Ω} (a : Fin N → Ω) (S : Finset (Fin N →₀ ℕ))
    (c : (Fin N →₀ ℕ) → F) :
    MvPolynomial.eval₂ (F.val : F →+* Ω) a (∑ e ∈ S, MvPolynomial.monomial e (c e)) =
      ∑ e ∈ S, (c e : Ω) * ∏ i, a i ^ e i := by
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem sum_mul_prod_pow_mem_adjoinParams (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (S : Finset (Fin N →₀ ℕ))
    (c : (Fin N →₀ ℕ) → K) : (∑ e ∈ S, (c e : Ω) * ∏ i, a i ^ e i) ∈ adjoinParams K a := by
  refine sum_mem fun e _ => mul_mem ((le_sup_left : K ≤ adjoinParams K a) (c e).2) (prod_mem fun i _ => pow_mem ?_ _)
  exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem isGaussTuple_adjoinParams_swap {K : IntermediateField k Ω} {u : Ω} {ρ : ℝ≥0} {N : ℕ} {a : Fin N → Ω}
    (h1 : IsGaussTuple (normValuation Ω) K.val a 1) (h2 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val ![u] ![ρ]) :
    IsGaussTuple (normValuation Ω) (adjoinParams K ![u]).val a 1 := by
  classical
  refine ⟨h1.1, fun p d => ?_⟩
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
  set S := p.support
  by_cases hd : d ∉ S
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  push Not at hd
  have hrep : ∀ e, ∃ r s : K[X], ((p.coeff e : adjoinParams K ![u]) : Ω) = aeval u r / aeval u s := fun e =>
    Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.exists_eq_aeval_div_aeval_of_mem_sup (by rw [← adjoinParams_single_eq_sup]; exact (p.coeff e).2)
  choose r s hrs using hrep
  have hs0 : ∀ e ∈ S, aeval u (s e) ≠ 0 := by
    intro e he h
    apply MvPolynomial.mem_support_iff.1 he
    apply Subtype.ext; rw [hrs e, h, div_zero]; rfl
  let P : (Fin N →₀ ℕ) → K[X] := fun e => r e * ∏ e' ∈ S.erase e, s e'
  let D : Ω := ∏ e ∈ S, aeval u (s e)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 hs0
  have hP : ∀ e ∈ S, aeval u (P e) = D * ((p.coeff e : adjoinParams K ![u]) : Ω) := by
    intro e he
    simp only [P, D, map_mul, map_prod]
    rw [hrs e, ← Finset.mul_prod_erase S _ he]
    field_simp [hs0 e he]
  have hDe : D * MvPolynomial.eval₂ ((adjoinParams K ![u]).val : adjoinParams K ![u] →+* Ω) a p =
      ∑ e ∈ S, aeval u (P e) * ∏ i, a i ^ e i := by
    rw [MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hP e he, mul_assoc]; rfl
  let M := S.sup (fun e => (P e).natDegree) + 1
  have hlt : ∀ e ∈ S, (P e).natDegree < M := fun e he =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun e => (P e).natDegree) he)
  let α : ℕ → Ω := fun j => ∑ e ∈ S, ((P e).coeff j : Ω) * ∏ i, a i ^ e i
  have hα : ∀ j, α j ∈ adjoinParams K a := fun j => sum_mul_prod_pow_mem_adjoinParams K a S (fun e => (P e).coeff j)
  have hsum : D * MvPolynomial.eval₂ ((adjoinParams K ![u]).val : adjoinParams K ![u] →+* Ω) a p =
      ∑ j ∈ Finset.range M, α j * u ^ j := by
    rw [hDe]; simp only [α, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [aeval_eq_sum_range' (hlt e he), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; simp only [IntermediateField.algebraMap_apply]; ring
  set E := MvPolynomial.eval₂ ((adjoinParams K ![u]).val : adjoinParams K ![u] →+* Ω) a p with hE
  have hu : normValuation Ω u = ρ := by simpa using h2.1 0
  have hb2 : ∀ j ∈ Finset.range M, normValuation Ω (α j) * ρ ^ j ≤ normValuation Ω (D * E) := by
    intro j hj
    let q : MvPolynomial (Fin 1) (adjoinParams K a) :=
      ∑ j' ∈ Finset.range M, MvPolynomial.monomial (Finsupp.single 0 j') ⟨α j', hα j'⟩
    have hq := h2.2 q (Finsupp.single 0 j)
    have hc : q.coeff (Finsupp.single 0 j) = ⟨α j, hα j⟩ := by
      simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        (Finsupp.single_injective _).eq_iff]
      simp [hj]
    have he : MvPolynomial.eval₂ ((adjoinParams K a).val : adjoinParams K a →+* Ω) ![u] q = ∑ j' ∈ Finset.range M, α j' * u ^ j' := by
      simp only [q, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finsupp.prod_single_index (by simp)]; rfl
    rw [hc, he, ← hsum] at hq
    simpa using hq
  have hb1 : ∀ j, normValuation Ω ((P d).coeff j : Ω) ≤ normValuation Ω (α j) := by
    intro j
    have := h1.2 (∑ e ∈ S, MvPolynomial.monomial e ((P e).coeff j)) d
    rw [coeff_sum_monomial S _ hd, eval₂_sum_monomial] at this
    simpa using this
  have hMulCoeffLe : normValuation Ω D * normValuation Ω ((p.coeff d : adjoinParams K ![u]) : Ω) ≤ normValuation Ω D * normValuation Ω E := by
    rw [← map_mul, ← map_mul, ← hP d hd, aeval_eq_sum_range' (hlt d hd)]
    refine Valuation.map_sum_le _ fun j hj => ?_
    rw [Algebra.smul_def, map_mul, map_pow, IntermediateField.algebraMap_apply, hu]
    exact (mul_le_mul_left (hb1 j) _).trans (hb2 j hj)
  have hpos : 0 < normValuation Ω D := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hD)
  exact le_of_mul_le_mul_left hMulCoeffLe hpos

end MonomialSumsInAdjoinParams
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
