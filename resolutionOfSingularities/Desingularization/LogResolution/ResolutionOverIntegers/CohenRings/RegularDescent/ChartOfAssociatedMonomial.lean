import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartRefinementAway
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.AdicLimitCongruence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LogLiftAtBoundaryPoint

theorem exists_adicCompletion_map {R R1 : Type u} [CommRing R] [CommRing R1] (πI : Ideal R) (πI1 : Ideal R1) (j : R →+* R1)
    (hj : πI.map j ≤ πI1) : ∃ F : AdicCompletion πI R →+* AdicCompletion πI1 R1,
      ∀ r, F (algebraMap R _ r) = algebraMap R1 _ (j r) := by
  have hn : ∀ n, πI ^ n ≤ (πI1 ^ n).comap j := fun n =>
    Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hj n)
  let fam : (n : ℕ) → AdicCompletion πI R →+* R1 ⧸ πI1 ^ n := fun n =>
    (Ideal.quotientMap (πI1 ^ n) j (hn n)).comp (AdicCompletion.evalₐ πI n).toRingHom
  have hfam : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow πI1 hle).comp (fam n) = fam m := by
    intro m n hle
    ext x
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ πI n x)
    have hm : AdicCompletion.evalₐ πI m x = Ideal.Quotient.mk _ c := by
      rw [← FrobeniusIdealRefinement.factorPow_evalAlgHom πI hle x, ← hc]; rfl
    simp only [fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hc, hm, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
    rfl
  refine ⟨AdicCompletion.liftRingHom πI1 fam hfam, fun r => AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [AdicCompletion.evalₐ_liftRingHom]
  simp only [fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

theorem exists_quotient_ringHom_compatible {p n n1 : ℕ} {S S1 : Type u} [CommRing S] [CommRing S1] (C : StrictLogChart p n S) (C1 : StrictLogChart p n1 S1)
    {A A1 : Type u} [CommRing A] [CommRing A1] {πI : Ideal A} {πI1 : Ideal A1} (E : ChartOfAffine C A πI)
    (E1 : ChartOfAffine C1 A1 πI1) (j : A →+* A1) (hj : πI.map j ≤ πI1) :
    ∃ φ0 : S →+* S1 ⧸ Ideal.span {C1.definingEquation p},
      ∀ (a : A) (s : S), Ideal.Quotient.mk _ s = E.ι a → φ0 s = E1.ι (j a) := by
  obtain ⟨e, he⟩ := FrobeniusIdealRefinement.exists_ringEquiv_adicCompletion_of_chartOfAffine C E
  obtain ⟨e1, he1⟩ := FrobeniusIdealRefinement.exists_ringEquiv_adicCompletion_of_chartOfAffine C1 E1
  obtain ⟨F, hF⟩ := exists_adicCompletion_map πI πI1 j hj
  refine ⟨e1.symm.toRingHom.comp (F.comp (e.toRingHom.comp (Ideal.Quotient.mk _))), fun a s hs => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hs, he, hF, RingEquiv.symm_apply_eq, he1]

theorem exists_ringHom_lift_of_quotient_map {p : ℕ} [Fact p.Prime] {n n1 : ℕ} {S S1 : Type u} [CommRing S] [CommRing S1] (C : StrictLogChart p n S)
    (C1 : StrictLogChart p n1 S1) (φ0 : S →+* S1 ⧸ Ideal.span {C1.definingEquation p}) (val : Fin n → S1)
    (hval : ∀ i, Ideal.Quotient.mk _ (val i) = φ0 (C.coord i)) :
    ∃ Φ : S →+* S1, (Ideal.Quotient.mk _).comp Φ = φ0 ∧ ∀ i, Φ (C.coord i) = val i :=
  formalEtaleLiftExists p S n C.coord C.fpair S1 C1.completionIdeal (Ideal.span {C1.definingEquation p}) (formalEtaleTarget_completionIdeal_definingEquation C1) φ0 val hval

theorem exists_chartOfAffine_of_associated_monomial {p : ℕ} {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) {A : Type u} [CommRing A]
    {πI : Ideal A} (E : ChartOfAffine C A πI) (β : Fin n → ℕ) (xs : Finset (Fin n)) (hxs : xs.Nonempty)
    (hpos : ∀ l ∈ xs, 1 ≤ β l) (hzero : ∀ l ∉ xs, β l = 0) (g'' v : S) (hv : IsUnit v)
    (hFF : (p : S) - (∏ l, C.coord l ^ β l) * g'' = v * C.definingEquation p) (X1 X2 r1 r2 : A)
    (hX1 : E.ι X1 = Ideal.Quotient.mk _ (∏ l, C.coord l ^ β l)) (hX2 : E.ι X2 = Ideal.Quotient.mk _ C.monomial)
    (hπ : πI = Ideal.span {X2}) (e1 : X1 = r1 * X2) (e2 : X2 = r2 * X1) :
    ∃ (C'' : StrictLogChart p n S) (E'' : ChartOfAffine C'' A (Ideal.span {X1})), C''.xs = xs ∧ C''.α = β ∧
      (∀ l, C''.coord l = C.coord l) ∧ C''.g = g'' ∧
      ∀ (a : A) (s : S), Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = E.ι a →
        Ideal.Quotient.mk (Ideal.span {C''.definingEquation p}) s = E''.ι a := by
  have hspan : Ideal.span {X1} = Ideal.span {X2} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
    · exact ⟨r1, by rw [e1, mul_comm]⟩
    · exact ⟨r2, by rw [e2, mul_comm]⟩
  obtain ⟨ρ1, hρ1⟩ := Ideal.Quotient.mk_surjective (E.ι r1)
  obtain ⟨ρ2, hρ2⟩ := Ideal.Quotient.mk_surjective (E.ι r2)
  have hxβ : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (∏ l, C.coord l ^ β l) =
      Ideal.Quotient.mk _ ρ1 * Ideal.Quotient.mk _ C.monomial := by
    rw [hρ1, ← hX2, ← map_mul, ← e1, hX1]
  have hxα : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial =
      Ideal.Quotient.mk _ ρ2 * Ideal.Quotient.mk _ (∏ l, C.coord l ^ β l) := by
    rw [hρ2, ← hX1, ← map_mul, ← e2, hX2]
  have hβcc : (∏ l, C.coord l ^ β l) ∈ C.completionIdeal := by
    have h1 : (∏ l, C.coord l ^ β l) - ρ1 * C.monomial ∈ Ideal.span {C.definingEquation p} := by
      rw [← Ideal.Quotient.eq, map_mul, hxβ]
    have h2 : Ideal.span {C.definingEquation p} ≤ C.completionIdeal := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact definingEquation_mem_completionIdeal C
    have e : (∏ l, C.coord l ^ β l) = ((∏ l, C.coord l ^ β l) - ρ1 * C.monomial) + ρ1 * C.monomial := by ring
    rw [e]
    exact Ideal.add_mem _ (h2 h1) (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hcomp : IsAdicComplete (Ideal.span {(p : S), ∏ l, C.coord l ^ β l}) S := by
    refine Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdicLimitCongruence.isAdicComplete_of_le_of_fg C.completionIdeal (isAdicComplete_completionIdeal C) _
      (Submodule.fg_span (Set.toFinite _)) ?_
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact hβcc
  let C'' : StrictLogChart p n S :=
    { xs := xs
      xs_ne := hxs
      τ := C.τ
      fpair := C.fpair
      noeth := C.noeth
      α := β
      α_pos := hpos
      α_zero := hzero
      g := g''
      complete := hcomp }
  have hC''x : C''.monomial = ∏ l, C.coord l ^ β l := rfl
  have hC''FF : C''.definingEquation p = v * C.definingEquation p := by rw [definingEquation_eq, hC''x]; exact hFF
  have hI : Ideal.span {C.definingEquation p} = Ideal.span {C''.definingEquation p} := by
    rw [hC''FF, Ideal.span_singleton_mul_left_unit hv]
  let e : (S ⧸ Ideal.span {C.definingEquation p}) ≃+* (S ⧸ Ideal.span {C''.definingEquation p}) := Ideal.quotEquivOfEq hI
  have he : ∀ z : S, e (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z := fun z => Ideal.quotEquivOfEq_mk hI z
  have hxα'' : Ideal.Quotient.mk (Ideal.span {C''.definingEquation p}) C.monomial ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {C''.definingEquation p}) C''.monomial} := by
    rw [← he C.monomial, hxα, map_mul, he, he, hC''x]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hxβ' : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (∏ l, C.coord l ^ β l) ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial} := by
    rw [hxβ]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨C'', { ι := e.toRingHom.comp E.ι, hπ := ?_, modπ := fun m => ⟨fun s => ?_, fun r ⟨y, hy⟩ => ?_⟩ },
    rfl, rfl, fun l => rfl, rfl, fun a s hs => ?_⟩
  · rw [Ideal.map_span, Set.image_singleton, RingHom.comp_apply, hX1]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [he]; rfl
  · obtain ⟨r, y, hry⟩ := (E.modπ m).1 s
    refine ⟨r, (FrobeniusIdealRefinement.mem_span_monomial_pow_iff C'' m _).1 ?_⟩
    have h1 : Ideal.Quotient.mk (Ideal.span {C''.definingEquation p}) s - (e.toRingHom.comp E.ι) r =
        Ideal.Quotient.mk _ (C.monomial ^ m * y) := by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← he s, ← map_sub, hry, he]
    rw [h1, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxα'' m)
  · have h1 : E.ι r = Ideal.Quotient.mk _ (C''.monomial ^ m * y) := by
      apply e.injective
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hy
      rw [hy, he]
    have h2 : E.ι r ∈ (Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial}) ^ m := by
      rw [h1, map_mul, map_pow, hC''x]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxβ' m)
    obtain ⟨y', hy'⟩ := (FrobeniusIdealRefinement.mem_span_monomial_pow_iff C m _).1 h2
    have := (E.modπ m).2 r ⟨y', hy'⟩
    rwa [hπ, ← hspan] at this
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hs, he]

end LogLiftAtBoundaryPoint
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
