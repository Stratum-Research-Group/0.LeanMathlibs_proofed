import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartOfAssociatedMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LogLiftAtBoundaryPoint

def ChartIdealCongruence.congrIdeal {p n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {A : Type u} [CommRing A]
    {I J : Ideal A} (E : ChartOfAffine C A I) (h : I = J) : ChartOfAffine C A J where
  ι := E.ι
  hπ := h ▸ E.hπ
  modπ := h ▸ E.modπ

theorem exists_logLift_chartOfAffine_away {p : ℕ} [hp : Fact p.Prime] (hCN : AdicCompletionNoetherian.{u}) {n n' : ℕ} {S S1 : Type u} [CommRing S]
    [CommRing S1] (C : StrictLogChart p n S) (C1 : StrictLogChart p n' S1) {A A1 A2 : Type u} [CommRing A] [CommRing A1] [CommRing A2]
    {πa : Ideal A} (E : ChartOfAffine C A πa) (X2' : A1) (E1 : ChartOfAffine C1 A1 (Ideal.span {X2'}))
    (j : A →+* A1) (Φ1 : S →+* S1)
    (hΦ1 : ∀ a s, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a → Ideal.Quotient.mk _ (Φ1 s) = E1.ι (j a))
    (a : Fin n → Fin n' → ℕ) (ũ : Fin n → S1) (hũ : ∀ i, IsUnit (ũ i))
    (hΦt : ∀ i ∈ C.xs, Φ1 (C.coord i) = (∏ l, C1.coord l ^ a i l) * ũ i)
    (xs'' : Finset (Fin n')) (hxs'' : xs''.Nonempty) (hxs1 : xs'' ⊆ C1.xs)
    (hβ : ∀ l, l ∈ xs'' ↔ ∑ i ∈ C.xs, C.α i * a i l ≠ 0)
    (v1 : S1) (hv1 : Φ1 (C.definingEquation p) = v1 * C1.definingEquation p) (aa : A1) (h2 : S1)
    (hh2 : E1.ι aa = Ideal.Quotient.mk _ h2) (y : S1)
    (hy : Ideal.Quotient.mk (Ideal.span {C1.definingEquation p}) v1 - E1.ι aa = Ideal.Quotient.mk _ (C1.monomial * y))
    [Algebra A1 A2] [IsLocalization.Away aa A2]
    (yA : Fin n' → A1) (hyA : ∀ l, E1.ι (yA l) = Ideal.Quotient.mk _ (C1.coord l))
    (r1 r2 : A1) (hX2' : X2' = ∏ l, yA l ^ C1.α l)
    (e1 : ∏ l, yA l ^ (∑ i ∈ C.xs, C.α i * a i l) = r1 * X2')
    (e2 : X2' = r2 * ∏ l, yA l ^ (∑ i ∈ C.xs, C.α i * a i l)) :
    ∃ (S2 : Type u) (_ : CommRing S2) (C'' : StrictLogChart p n' S2)
      (E'' : ChartOfAffine C'' A2 (Ideal.span {∏ l, algebraMap A1 A2 (yA l) ^ C''.α l})) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C''),
      C''.xs = xs'' ∧ (∀ l, C''.α l = ∑ i ∈ C.xs, C.α i * a i l) ∧
      (∀ l, E''.ι (algebraMap A1 A2 (yA l)) = Ideal.Quotient.mk _ (C''.coord l)) ∧
      ∀ a s, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a →
        Ideal.Quotient.mk _ (L.Φ s) = E''.ι (algebraMap A1 A2 (j a)) := by
  classical
  have hpp : p.Prime := hp.out
  set β : Fin n' → ℕ := fun l => ∑ i ∈ C.xs, C.α i * a i l with hβdef
  obtain ⟨E2, hE2⟩ := exists_refine_chartOfAffine_away hpp hCN C1 E1 aa h2 hh2 A2
  have hβ0 : ∀ l, l ∉ xs'' → β l = 0 := fun l hl => by
    by_contra hc; exact hl ((hβ l).2 hc)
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
  let g'' := U2 * Φ2 C.g
  have eΦFF : Φ2 (C.definingEquation p) = refinementMap C1 h2 v1 * (FrobeniusIdealRefinement.refine hpp hCN C1 h2).definingEquation p := by
    show refinementMap C1 h2 (Φ1 (C.definingEquation p)) = _
    rw [hv1, map_mul, refine_definingEquation]
  have hFF'' : (p : AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C1 h2) (Localization.Away h2)) -
      (∏ l, (FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l ^ β l) * g'' = refinementMap C1 h2 v1 * (FrobeniusIdealRefinement.refine hpp hCN C1 h2).definingEquation p := by
    rw [← eΦFF, definingEquation_eq, map_sub, map_mul, map_natCast, hmon]
    ring
  have hE2y : ∀ l, E2.ι (algebraMap A1 A2 (yA l)) =
      Ideal.Quotient.mk _ ((FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l) := by
    intro l
    rw [hE2, hyA l, refinementQuotientMap_mk, refine_coord]
  have hιprod : ∀ γ : Fin n' → ℕ,
      E2.ι (algebraMap A1 A2 (∏ l, yA l ^ γ l)) =
        Ideal.Quotient.mk _ (∏ l, (FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l ^ γ l) := by
    intro γ
    simp only [map_prod, map_pow]
    exact Finset.prod_congr rfl fun l _ => by rw [hE2y l]
  have hX1 := hιprod β
  have hX2 : E2.ι (algebraMap A1 A2 X2') = Ideal.Quotient.mk _ (FrobeniusIdealRefinement.refine hpp hCN C1 h2).monomial := by
    have e : algebraMap A1 A2 X2' = algebraMap A1 A2 (∏ l, yA l ^ C1.α l) := by rw [hX2']
    rw [e, hιprod C1.α]
    rfl
  have hπ2 : (Ideal.span {X2'}).map (algebraMap A1 A2) = Ideal.span {algebraMap A1 A2 X2'} := by
    rw [Ideal.map_span, Set.image_singleton]
  have e1' : algebraMap A1 A2 (∏ l, yA l ^ β l) = algebraMap A1 A2 r1 * algebraMap A1 A2 X2' := by
    rw [← map_mul, ← e1]
  have e2' : algebraMap A1 A2 X2' = algebraMap A1 A2 r2 * algebraMap A1 A2 (∏ l, yA l ^ β l) := by
    rw [← map_mul, ← e2]
  have hpos : ∀ l ∈ xs'', 1 ≤ β l := fun l hl => Nat.one_le_iff_ne_zero.2 ((hβ l).1 hl)
  obtain ⟨C'', E'', hxs, hα, ht, hg, hlift⟩ := exists_chartOfAffine_of_associated_monomial (FrobeniusIdealRefinement.refine hpp hCN C1 h2) E2 β xs'' hxs'' hpos hβ0
    g'' (refinementMap C1 h2 v1) hv2 hFF'' _ _ (algebraMap A1 A2 r1) (algebraMap A1 A2 r2) hX1 hX2 hπ2 e1' e2'
  have hspanE : Ideal.span {algebraMap A1 A2 (∏ l, yA l ^ β l)} =
      Ideal.span {∏ l, algebraMap A1 A2 (yA l) ^ C''.α l} := by
    rw [hα, map_prod]; simp only [map_pow]
  have hC''x : C''.monomial = ∏ l, (FrobeniusIdealRefinement.refine hpp hCN C1 h2).coord l ^ β l := by
    simp only [StrictLogChart.monomial, ht, hα]
  let L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C'' :=
    { Φ := Φ2
      a := fun i l => if i ∈ C.xs then a i l else 0
      a_zero := fun i l hl => by
        split_ifs with hi
        · rw [hxs] at hl
          have h0 := (Finset.sum_eq_zero_iff.1 (hβ0 l hl)) i hi
          rcases mul_eq_zero.1 h0 with h | h
          · exact absurd h (by have := C.α_pos i hi; omega)
          · exact h
        · rfl
      u := fun i => if i ∈ C.xs then ũ2 i else 1
      u_unit := fun i => by
        split_ifs
        · exact hũ2 i
        · exact isUnit_one
      hx := fun i hi => by
        simp only [hi, if_true, ht]
        exact hΦ2t i hi
      v := 1
      v_unit := isUnit_one
      map_equation_eq_unit_mul := by
        rw [one_mul, definingEquation_eq C'', hg, hC''x, hFF'', eΦFF]
      wπ := U2
      wπ_unit := hU2
      hπ := by
        show Φ2 C.monomial = _
        rw [hmon, ← hC''x]
        rfl }
  refine ⟨_, _, C'', ChartIdealCongruence.congrIdeal E'' hspanE, L, hxs, fun l => by rw [hα], fun l => ?_, fun a s hs => ?_⟩
  · show E''.ι _ = _
    rw [ht]
    exact (hlift _ _ (hE2y l).symm).symm
  · show Ideal.Quotient.mk _ (Φ2 s) = E''.ι _
    refine hlift _ _ ?_
    rw [hE2, ← hΦ1 a s hs, refinementQuotientMap_mk]
    rfl

end LogLiftAtBoundaryPoint
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
