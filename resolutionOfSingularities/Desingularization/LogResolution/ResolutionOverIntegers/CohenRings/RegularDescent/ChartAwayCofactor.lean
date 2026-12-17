import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AssociatedMonomials
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace AssociatedMonomialCofactor
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint

theorem exists_chartOfAffine_logLift_refine_away {p : ℕ} [hp : Fact p.Prime] (hCN : AdicCompletionNoetherian.{u}) {n n' : ℕ} {S S1 : Type u} [CommRing S]
    [CommRing S1] (C : StrictLogChart p n S) (C1 : StrictLogChart p n' S1) {A A1 A2 : Type u} [CommRing A] [CommRing A1] [CommRing A2]
    {πa : Ideal A} (E : ChartOfAffine C A πa) (πI1 : Ideal A1) (E1 : ChartOfAffine C1 A1 πI1)
    (j : A →+* A1) (Φ1 : S →+* S1)
    (hΦ1 : ∀ a s, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a → Ideal.Quotient.mk _ (Φ1 s) = E1.ι (j a))
    (a : Fin n → Fin n' → ℕ) (ha0 : ∀ i ∈ C.xs, ∀ l, l ∉ C1.xs → a i l = 0) (ũ : Fin n → S1)
    (hũ : ∀ i, IsUnit (ũ i)) (hΦt : ∀ i ∈ C.xs, Φ1 (C.coord i) = (∏ l, C1.coord l ^ a i l) * ũ i)
    (w : S1) (hw : IsUnit w) (hmonT : ∏ l, C1.coord l ^ (∑ i ∈ C.xs, C.α i * a i l) = C1.monomial * w)
    (v1 : S1) (hv1 : Φ1 (C.definingEquation p) = v1 * C1.definingEquation p) (aa : A1) (h2 : S1)
    (hh2 : E1.ι aa = Ideal.Quotient.mk _ h2) (y : S1)
    (hy : Ideal.Quotient.mk (Ideal.span {C1.definingEquation p}) v1 - E1.ι aa = Ideal.Quotient.mk _ (C1.monomial * y))
    [Algebra A1 A2] [IsLocalization.Away aa A2] :
    ∃ (E2 : ChartOfAffine (FrobeniusIdealRefinement.refine hp.out hCN C1 h2) A2 (πI1.map (algebraMap A1 A2)))
      (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C (FrobeniusIdealRefinement.refine hp.out hCN C1 h2)),
      (∀ a1, E2.ι (algebraMap A1 A2 a1) = refinementQuotientMap hp.out hCN C1 h2 (E1.ι a1)) ∧
      ∀ a s, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a →
        Ideal.Quotient.mk _ (L.Φ s) = E2.ι (algebraMap A1 A2 (j a)) := by
  classical
  have hpp : p.Prime := hp.out
  set β : Fin n' → ℕ := fun l => ∑ i ∈ C.xs, C.α i * a i l with hβdef
  obtain ⟨E2, hE2⟩ := exists_refine_chartOfAffine_away hpp hCN C1 E1 aa h2 hh2 A2
  have hv2 : IsUnit (refinementMap C1 h2 v1) := by
    have h1 : v1 - (h2 + C1.monomial * y) ∈ Ideal.span {C1.definingEquation p} := by
      rw [← Ideal.Quotient.eq, map_add, ← hh2, ← hy]; ring
    have h2' : refinementMap C1 h2 v1 - refinementMap C1 h2 h2 ∈ (FrobeniusIdealRefinement.refine hpp hCN C1 h2).completionIdeal := by
      have e : refinementMap C1 h2 v1 - refinementMap C1 h2 h2 = refinementMap C1 h2 (v1 - (h2 + C1.monomial * y)) +
          (FrobeniusIdealRefinement.refine hpp hCN C1 h2).monomial * refinementMap C1 h2 y := by
        rw [refine_monomial]; simp only [map_sub, map_add, map_mul]; ring
      rw [e]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h1
      rw [← hd, map_mul, ← refine_definingEquation hpp hCN]
      exact Ideal.mul_mem_left _ _ (definingEquation_mem_completionIdeal _)
    apply isUnit_of_isUnit_mk_of_le_jacobson (completionIdeal_le_jacobson_bot (FrobeniusIdealRefinement.refine hpp hCN C1 h2))
    rw [Ideal.Quotient.eq.2 h2']
    exact (isUnit_refinementMap_self C1 h2).map _
  let ũ2 : Fin n → AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C1 h2) (Localization.Away h2) := fun i => refinementMap C1 h2 (ũ i)
  have hũ2 : ∀ i, IsUnit (ũ2 i) := fun i => (hũ i).map _
  let U2 := ∏ i ∈ C.xs, ũ2 i ^ C.α i
  have hU2 : IsUnit U2 := IsUnit.prod_iff.2 fun i _ => (hũ2 i).pow _
  let Φ2 := (refinementMap C1 h2).comp Φ1
  have hΦ2t : ∀ i ∈ C.xs, Φ2 (C.coord i) = (∏ l, (FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l ^ a i l) * ũ2 i := by
    intro i hi
    show refinementMap C1 h2 (Φ1 (C.coord i)) = _
    rw [hΦt i hi, map_mul, map_prod]
    simp only [map_pow, refine_coord]
    rfl
  have hmon : Φ2 C.monomial = (∏ l, (FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l ^ β l) * U2 := by
    have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod C.xs C.α C.α_zero a (fun l => (FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l) ũ2
      (fun i => Φ2 (C.coord i)) hΦ2t
    show Φ2 (∏ i, C.coord i ^ C.α i) = _
    rw [map_prod]; simp only [map_pow]; exact this
  have hβ2 : (∏ l, (FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l ^ β l) = (FrobeniusIdealRefinement.refine hpp hCN C1 h2).monomial * refinementMap C1 h2 w := by
    rw [refine_monomial, ← map_mul, ← hmonT, map_prod]
    simp only [map_pow, refine_coord]
    rfl
  have eΦFF : Φ2 (C.definingEquation p) = refinementMap C1 h2 v1 * (FrobeniusIdealRefinement.refine hpp hCN C1 h2).definingEquation p := by
    show refinementMap C1 h2 (Φ1 (C.definingEquation p)) = _
    rw [hv1, map_mul, refine_definingEquation]
  let L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C (FrobeniusIdealRefinement.refine hpp hCN C1 h2) :=
    { Φ := Φ2
      a := fun i l => if i ∈ C.xs then a i l else 0
      a_zero := fun i l hl => by
        split_ifs with hi
        · exact ha0 i hi l hl
        · rfl
      u := fun i => if i ∈ C.xs then ũ2 i else 1
      u_unit := fun i => by
        split_ifs
        · exact hũ2 i
        · exact isUnit_one
      hx := fun i hi => by
        simp only [hi, if_true]
        exact hΦ2t i hi
      v := refinementMap C1 h2 v1
      v_unit := hv2
      map_equation_eq_unit_mul := eΦFF
      wπ := refinementMap C1 h2 w * U2
      wπ_unit := (hw.map _).mul hU2
      hπ := by
        show Φ2 C.monomial = (FrobeniusIdealRefinement.refine hpp hCN C1 h2).monomial * (refinementMap C1 h2 w * U2)
        rw [hmon, hβ2]; ring }
  refine ⟨E2, L, hE2, fun a s hs => ?_⟩
  show Ideal.Quotient.mk _ (Φ2 s) = E2.ι _
  rw [hE2, ← hΦ1 a s hs, refinementQuotientMap_mk]
  rfl

theorem exists_chartOfAffine_away_ringHom_cofactor {p : ℕ} (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) {n : ℕ} {S : Type u} [CommRing S]
    (C : StrictLogChart p n S) {A : Type u} [CommRing A] {X : A} (E : ChartOfAffine C A (Ideal.span {X})) (f : A)
    (A1 : Type u) [CommRing A1] [Algebra A A1] [IsLocalization.Away f A1] :
    ∃ (S1 : Type u) (_ : CommRing S1) (C1 : StrictLogChart p n S1) (E1 : ChartOfAffine C1 A1 (Ideal.span {algebraMap A A1 X}))
      (θ1 : S →+* S1), C1.xs = C.xs ∧ C1.α = C.α ∧ (∀ l, C1.coord l = θ1 (C.coord l)) ∧ C1.g = θ1 C.g ∧
      ∀ (a : A) (s : S), Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a →
        E1.ι (algebraMap A A1 a) = Ideal.Quotient.mk _ (θ1 s) := by
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (E.ι f)
  obtain ⟨E1, hE1⟩ := exists_refine_chartOfAffine_away hp hCN C E f h hh.symm A1
  have hspan : (Ideal.span {X}).map (algebraMap A A1) = Ideal.span {algebraMap A A1 X} := by
    rw [Ideal.map_span, Set.image_singleton]
  refine ⟨_, _, FrobeniusIdealRefinement.refine hp hCN C h, ChartIdealCongruence.congrIdeal E1 hspan, refinementMap C h, rfl, rfl, refine_coord hp hCN C h, rfl, ?_⟩
  intro a s hs
  show E1.ι _ = _
  rw [hE1, ← hs, refinementQuotientMap_mk]

end AssociatedMonomialCofactor
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
