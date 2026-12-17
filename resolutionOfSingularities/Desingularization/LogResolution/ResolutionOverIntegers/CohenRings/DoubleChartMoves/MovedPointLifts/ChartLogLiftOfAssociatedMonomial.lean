import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogLiftRefinement
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

theorem exists_chart_logLift_of_monomial_associated {p n n' : ℕ} [Fact p.Prime] {S S1 A A1 : Type u} [CommRing S] [CommRing S1] [CommRing A] [CommRing A1]
    (C : StrictLogChart p n S) (C1 : StrictLogChart p n' S1) {x : Fin n → A} (E : ChartOfAffine C A (Ideal.span {∏ i, x i ^ C.α i}))
    (hx : ∀ i, E.ι (x i) = Ideal.Quotient.mk _ (C.coord i)) {y : Fin n' → A1}
    (E1 : ChartOfAffine C1 A1 (Ideal.span {∏ l, y l ^ C1.α l})) (hy : ∀ l, E1.ι (y l) = Ideal.Quotient.mk _ (C1.coord l))
    (jA : A →+* A1) (a : Fin n → Fin n' → ℕ) (w : Fin n → A1) (hw : ∀ i ∈ C.xs, IsUnit (w i))
    (hxw : ∀ i ∈ C.xs, jA (x i) = (∏ l, y l ^ a i l) * w i) (β : Fin n' → ℕ) (hβ : ∀ l, β l = ∑ i ∈ C.xs, C.α i * a i l)
    (hβxs : ∀ l, β l ≠ 0 → l ∈ C1.xs) (hne : ∃ l, β l ≠ 0) (r1 r2 : A1)
    (e1 : ∏ l, y l ^ β l = r1 * ∏ l, y l ^ C1.α l) (e2 : ∏ l, y l ^ C1.α l = r2 * ∏ l, y l ^ β l) :
    ∃ (C'' : StrictLogChart p n' S1) (E'' : ChartOfAffine C'' A1 (Ideal.span {∏ l, y l ^ C''.α l})) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C''),
      (∀ l ∈ C''.xs, l ∈ C1.xs) ∧ C''.α = β ∧ (∀ l, C''.coord l = C1.coord l) ∧
      (∀ a s, Ideal.Quotient.mk _ s = E1.ι a → Ideal.Quotient.mk _ s = E''.ι a) ∧
      ∀ a s, Ideal.Quotient.mk _ s = E.ι a → Ideal.Quotient.mk _ (L.Φ s) = E''.ι (jA a) := by
  classical
  have hmono : ∀ e : Fin n' → ℕ, E1.ι (∏ l, y l ^ e l) = Ideal.Quotient.mk _ (∏ l, C1.coord l ^ e l) := fun e => by
    rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun l _ => by rw [map_pow, map_pow, hy]
  have hXa : jA (∏ i, x i ^ C.α i) = (∏ l, y l ^ β l) * ∏ i ∈ C.xs, w i ^ C.α i := by
    rw [map_prod]; simp_rw [map_pow, hβ]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod C.xs C.α C.α_zero a y w (fun i => jA (x i)) hxw
  obtain ⟨φ0, hφ0⟩ := LogLiftAtBoundaryPoint.exists_quotient_ringHom_compatible C C1 E E1 jA (by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton, hXa, e1]
    exact ⟨r1 * ∏ i ∈ C.xs, w i ^ C.α i, by ring⟩)
  choose lift hlift using fun z : S1 ⧸ Ideal.span {C1.definingEquation p} => Ideal.Quotient.mk_surjective z
  let u : Fin n → S1 := fun i => if i ∈ C.xs then lift (E1.ι (w i)) else 1
  have hu : ∀ i, IsUnit (u i) := fun i => by
    simp only [u]; split_ifs with hi
    · exact LogLiftAtBoundaryPoint.isUnit_of_isUnit_mk_definingEquation C1 (by rw [hlift]; exact (hw i hi).map _)
    · exact isUnit_one
  obtain ⟨Φ, hΦ, hΦt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.formalEtaleLiftExists p S n C.coord C.fpair S1 _ _ (LogLiftAtBoundaryPoint.formalEtaleTarget_completionIdeal_definingEquation C1) φ0
    (fun i => if i ∈ C.xs then (∏ l, C1.coord l ^ a i l) * u i else lift (E1.ι (jA (x i)))) (fun i => by
      rw [hφ0 _ _ (hx i).symm]
      split_ifs with hi
      · simp only [u, if_pos hi]; rw [map_mul, hlift, ← hmono, ← map_mul, hxw i hi]
      · exact hlift _)
  have hl : ∀ a s, Ideal.Quotient.mk _ s = E.ι a → Ideal.Quotient.mk _ (Φ s) = E1.ι (jA a) := fun a s hs =>
    (RingHom.congr_fun hΦ s).trans (hφ0 a s hs)
  have hΦx : ∀ i ∈ C.xs, Φ (C.coord i) = (∏ l, C1.coord l ^ a i l) * u i := fun i hi => by rw [hΦt, if_pos hi]
  have hΦπ : Φ (∏ i, C.coord i ^ C.α i) = (∏ l, C1.coord l ^ β l) * ∏ i ∈ C.xs, u i ^ C.α i := by
    rw [map_prod]; simp_rw [map_pow, hβ]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod C.xs C.α C.α_zero a C1.coord u (fun i => Φ (C.coord i)) hΦx
  have hF : Φ (C.definingEquation p) ∈ Ideal.span {C1.definingEquation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hl 0 _ (by
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _), map_zero, map_zero]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hF
  have hFF : (p : S1) - (∏ l, C1.coord l ^ β l) * ((∏ i ∈ C.xs, u i ^ C.α i) * Φ C.g) = v * C1.definingEquation p := by
    rw [hv, StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, StrictLogChart.monomial, hΦπ]; ring
  have hvU : IsUnit v := by
    by_contra hn
    obtain ⟨m, hm, hvm⟩ := exists_max_ideal_of_mem_nonunits hn
    have hcm : C1.completionIdeal ≤ m := (LogLiftAtBoundaryPoint.completionIdeal_le_jacobson_bot C1).trans
      (sInf_le (⟨bot_le, hm⟩ : (⊥ : Ideal S1) ≤ m ∧ m.IsMaximal) : (⊥ : Ideal S1).jacobson ≤ m)
    have hβm : (∏ l, C1.coord l ^ β l) ∈ m := by
      have e := hmono β
      rw [e1, map_mul, hmono, ← hlift (E1.ι r1), ← map_mul, Ideal.Quotient.eq] at e
      have h1 := hcm ((Ideal.span_singleton_le_iff_mem _).2 (LogLiftAtBoundaryPoint.definingEquation_mem_completionIdeal C1) e)
      have h2 : lift (E1.ι r1) * ∏ l, C1.coord l ^ C1.α l ∈ m := m.mul_mem_left _ (hcm (Ideal.subset_span (by simp [StrictLogChart.monomial])))
      simpa using m.sub_mem h2 h1
    obtain ⟨l, -, hl'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hm.isPrime)).1 hβm
    have hβl : β l ≠ 0 := fun h0 => hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa [h0] using hl'))
    have d1 : C1.coord l ∣ ∏ l, C1.coord l ^ β l :=
      (dvd_pow_self _ hβl).trans (Finset.dvd_prod_of_mem (fun l => C1.coord l ^ β l) (Finset.mem_univ l))
    have d2 : C1.coord l ∣ C1.monomial := (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C1.α_pos l (hβxs l hβl)))).trans
      (Finset.dvd_prod_of_mem (fun l => C1.coord l ^ C1.α l) (Finset.mem_univ l))
    have h1 : 1 - v ∈ Ideal.span {C1.coord l} := LogLiftAtBoundaryPoint.mem_span_coord_of_natCast_mul_mem C1 l (by
      have e : (p : S1) * (1 - v) = (∏ l, C1.coord l ^ β l) * ((∏ i ∈ C.xs, u i ^ C.α i) * Φ C.g) - C1.monomial * (v * C1.g) := by
        rw [StrictLogChart.definingEquation] at hFF; linear_combination hFF
      rw [e, Ideal.mem_span_singleton]
      exact dvd_sub (d1.mul_right _) (d2.mul_right _))
    have h2 : 1 - v ∈ m := (Ideal.span_singleton_le_iff_mem _).2 (hm.isPrime.mem_of_pow_mem _ hl') h1
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem h2 hvm))
  obtain ⟨C'', E'', hxs, hα, ht, hg, hE⟩ := LogLiftAtBoundaryPoint.exists_chartOfAffine_of_associated_monomial C1 E1 β (Finset.univ.filter fun l => β l ≠ 0)
    (by obtain ⟨l, hl⟩ := hne; exact ⟨l, by simpa using hl⟩)
    (fun l hl => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hl).2) (fun l hl => by simpa using hl) _ v hvU hFF
    _ _ r1 r2 (hmono β) (hmono C1.α) rfl e1 e2
  have hβ0 : ∀ i ∈ C.xs, ∀ l, β l = 0 → a i l = 0 := by
    intro i hi l hl
    rw [hβ] at hl
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff.1 hl) i hi)).resolve_left (by have := C.α_pos i hi; omega)
  refine ⟨C'', LogLiftAtBoundaryPoint.ChartIdealCongruence.congrIdeal E'' (by rw [hα]),
    { Φ := Φ, a := fun i l => if i ∈ C.xs then a i l else 0
      a_zero := fun i l hl => by
        split_ifs with hi
        · exact hβ0 i hi l (by rw [hxs] at hl; simpa using hl)
        · rfl
      u := u, u_unit := hu
      hx := fun i hi => by simp only [hi, if_true, ht]; exact hΦx i hi
      v := 1, v_unit := isUnit_one
      map_equation_eq_unit_mul := by rw [one_mul, ← hv, ← hFF, StrictLogChart.definingEquation, StrictLogChart.monomial, hg]; simp only [ht, hα]
      wπ := ∏ i ∈ C.xs, u i ^ C.α i, wπ_unit := IsUnit.prod_iff.2 fun i _ => (hu i).pow _
      hπ := by rw [hΦπ]; simp only [ht, hα] },
    fun l hl => hβxs l (by rw [hxs] at hl; exact (Finset.mem_filter.1 hl).2), hα, ht, hE,
    fun a s hs => hE _ _ (hl a s hs)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogLiftRefinement
