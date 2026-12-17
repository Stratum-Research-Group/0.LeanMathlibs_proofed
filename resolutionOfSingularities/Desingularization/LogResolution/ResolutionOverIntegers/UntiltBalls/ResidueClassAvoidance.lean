import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormSup
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

open NNReal Cardinal

universe u

theorem exists_forall_not_mem_of_finite {K ι : Type u} [Infinite K] (s : ι → Set K)
    (hs : ∀ i, (s i).Finite) (hcard : #ι < #K) : ∃ y, ∀ i, y ∉ s i := by
  by_cases hι : Finite ι
  · obtain ⟨y, hy⟩ := (Set.finite_iUnion hs).exists_notMem
    exact ⟨y, fun i hi => hy (Set.mem_iUnion.2 ⟨i, hi⟩)⟩
  · rw [not_finite_iff_infinite] at hι
    have h1 : #(⋃ i, s i) ≤ #ι := by
      refine (mk_iUnion_le s).trans ?_
      have h2 : (⨆ i, #(s i)) ≤ ℵ₀ := ciSup_le' fun i =>
        mk_le_aleph0_iff.2 (hs i).countable.to_subtype
      calc #ι * ⨆ i, #(s i) ≤ #ι * ℵ₀ := by gcongr
        _ ≤ #ι * #ι := by gcongr; exact aleph0_le_mk ι
        _ = #ι := mul_eq_self (aleph0_le_mk ι)
    by_contra hno
    push Not at hno
    have h3 : #K ≤ #(⋃ i, s i) := by
      refine mk_le_of_injective (f := fun y => (⟨y, ?_⟩ : ⋃ i, s i)) ?_
      · obtain ⟨i, hi⟩ := hno y
        exact Set.mem_iUnion.2 ⟨i, hi⟩
      · intro a b hab
        exact congrArg Subtype.val hab
    exact absurd (h3.trans h1) (not_le.2 hcard)

theorem exists_forall_eval_ne_zero {K : Type u} [Field K] [Infinite K] :
    ∀ (n : ℕ) {ι : Type u} (P : ι → MvPolynomial (Fin n) K), (∀ i, P i ≠ 0) → #ι < #K →
      ∃ x : Fin n → K, ∀ i, MvPolynomial.eval x (P i) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro ι P hP _
    refine ⟨Fin.elim0, fun i => ?_⟩
    have e := (P i).eq_C_of_isEmpty
    rw [e, MvPolynomial.eval_C]
    intro h0
    apply hP i
    rw [e, h0, map_zero]
  | succ n ih =>
    intro ι P hP hcard
    let Q := fun i => MvPolynomial.finSuccEquiv K n (P i)
    have hQ : ∀ i, Q i ≠ 0 := fun i h0 => hP i
      ((MvPolynomial.finSuccEquiv K n).injective (by rw [map_zero]; exact h0))
    obtain ⟨s, hs⟩ := ih (fun i => (Q i).leadingCoeff)
      (fun i => Polynomial.leadingCoeff_ne_zero.2 (hQ i)) hcard
    let R := fun i => (Q i).map (MvPolynomial.eval s)
    have hR : ∀ i, R i ≠ 0 := by
      intro i h0
      apply hs i
      have hc := congrArg (fun q : Polynomial K => q.coeff (Q i).natDegree) h0
      simp only [R, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hc
    obtain ⟨y, hy⟩ := exists_forall_not_mem_of_finite (fun i => {x | (R i).IsRoot x})
      (fun i => Polynomial.finite_setOfPred_isRoot (hR i)) hcard
    refine ⟨Fin.cons y s, fun i => ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact hy i

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ValuationLtOneIdeal

theorem card_resClasses_le (V : PerfectCompleteValuation p O) : #(ResClasses V) ≤ #(O ⧸ valLtOneIdeal V) := by
  refine mk_le_of_injective (f := fun s => Ideal.Quotient.mk (valLtOneIdeal V) s.2.choose) ?_
  intro s t hst
  have h1 := s.2.choose_spec
  have h2 := t.2.choose_spec
  simp only at hst
  rw [Ideal.Quotient.eq, mem_valLtOneIdeal] at hst
  apply Subtype.ext
  rw [h1, h2]
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hy
    have := V.v.map_add (y - s.2.choose) (s.2.choose - t.2.choose)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hy hst)
  · intro hy
    have := V.v.map_add (y - t.2.choose) (t.2.choose - s.2.choose)
    rw [sub_add_sub_cancel] at this
    refine lt_of_le_of_lt this (max_lt hy ?_)
    rw [← Valuation.map_neg, neg_sub]
    exact hst

theorem exists_forall_valuation_eval_eq_one (V : PerfectCompleteValuation p O) {n : ℕ} {ι : Type u} (g : ι → MvPolynomial (Fin n) O)
    (hg : ∀ i, ∃ I, V.v ((g i).coeff I) = 1) (hcard : #ι < #(ResClasses V)) :
    ∃ β : Fin n → O, ∀ i, V.v (MvPolynomial.eval β (g i)) = 1 := by
  haveI := isMaximal_valLtOneIdeal V
  letI : Field (O ⧸ valLtOneIdeal V) := Ideal.Quotient.field _
  obtain ⟨x, hx⟩ := exists_forall_eval_ne_zero n (fun i => (g i).map (Ideal.Quotient.mk (valLtOneIdeal V)))
    (fun i h0 => by
      obtain ⟨I, hI⟩ := hg i
      have := congrArg (MvPolynomial.coeff I) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem, mem_valLtOneIdeal,
        hI] at this
      exact lt_irrefl _ this)
    (hcard.trans_le (card_resClasses_le V))
  set β : Fin n → O := fun j => (Ideal.Quotient.mk_surjective (x j)).choose with hβ
  refine ⟨β, fun i => ?_⟩
  apply v_eq_one_of_not_mem_valLtOneIdeal V
  intro hm
  apply hx i
  have e : x = fun j => Ideal.Quotient.mk (valLtOneIdeal V) (β j) :=
    funext fun j => (Ideal.Quotient.mk_surjective (x j)).choose_spec.symm
  have e2 : Ideal.Quotient.mk (valLtOneIdeal V) (MvPolynomial.eval β (g i)) =
      MvPolynomial.eval₂ (Ideal.Quotient.mk (valLtOneIdeal V)) (fun j => Ideal.Quotient.mk (valLtOneIdeal V) (β j))
        (g i) := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
      RingHom.comp_id]
    rfl
  rw [e, MvPolynomial.eval_map, ← e2, Ideal.Quotient.eq_zero_iff_mem]
  exact hm

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint
