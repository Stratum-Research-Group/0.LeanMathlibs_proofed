import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RefinementQuotientMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LogLiftAtBoundaryPoint

section
variable {p : ℕ} (hp : p.Prime) (hCN : AdicCompletionNoetherian.{u}) {n : ℕ} {S : Type u} [CommRing S]

theorem exists_refine_chartOfAffine_away (C : StrictLogChart p n S) {A : Type u} [CommRing A] {πI : Ideal A} (E : ChartOfAffine C A πI)
    (f : A) (h : S) (hfh : E.ι f = Ideal.Quotient.mk _ h) (A1 : Type u) [CommRing A1] [Algebra A A1]
    [IsLocalization.Away f A1] :
    ∃ E1 : ChartOfAffine (FrobeniusIdealRefinement.refine hp hCN C h) A1 (πI.map (algebraMap A A1)),
      ∀ a, E1.ι (algebraMap A A1 a) = refinementQuotientMap hp hCN C h (E.ι a) := by
  have hu : IsUnit ((refinementQuotientMap hp hCN C h).comp E.ι f) := by
    rw [RingHom.comp_apply, hfh, refinementQuotientMap_mk]; exact (isUnit_refinementMap_self C h).map _
  let ι1 := IsLocalization.Away.lift (S := A1) f hu
  have key : ι1.comp (algebraMap A A1) = (refinementQuotientMap hp hCN C h).comp E.ι :=
    IsLocalization.Away.lift_comp (S := A1) f hu
  have hι1a : ∀ a, ι1 (algebraMap A A1 a) = refinementQuotientMap hp hCN C h (E.ι a) :=
    fun a => IsLocalization.Away.lift_eq (S := A1) f hu a
  have hι1f : ι1 (algebraMap A A1 f) = Ideal.Quotient.mk _ (refinementMap C h h) := by rw [hι1a, hfh, refinementQuotientMap_mk]
  have hfg := refinementIdeal_fg C h
  have hcc : ∀ m, ((FrobeniusIdealRefinement.refinementIdeal C h).map (algebraMap (Localization.Away h)
      (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h)))) ^ m ≤
      Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p} ⊔ Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).monomial ^ m} := by
    intro m
    rw [map_refinementIdeal_eq_completionIdeal hp hCN C h, completionIdeal_eq, definingEquation_eq]
    exact span_pair_pow_le_span_sub_mul_sup _ _ _ m
  have hsurj : ∀ (m : ℕ) (s : AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h)), ∃ r : A1, ∃ y,
      Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p}) s - ι1 r =
        Ideal.Quotient.mk _ ((FrobeniusIdealRefinement.refine hp hCN C h).monomial ^ m * y) := by
    intro m s
    obtain ⟨s0, hs0⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h) m s)
    have h1 := hcc m (FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq (FrobeniusIdealRefinement.refinementIdeal C h) hfg s s0 hs0.symm)
    obtain ⟨⟨s', ⟨_, k, rfl⟩⟩, hs'⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) s0
    try dsimp only at hs'
    obtain ⟨r, y, hry⟩ := (E.modπ m).1 s'
    refine ⟨algebraMap A A1 r * (IsLocalization.Away.invSelf f) ^ k, (FrobeniusIdealRefinement.mem_span_monomial_pow_iff _ m _).1 ?_⟩
    have hsplit : Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p}) s -
        ι1 (algebraMap A A1 r * IsLocalization.Away.invSelf f ^ k) =
        Ideal.Quotient.mk _ (s - algebraMap _ _ s0) + (Ideal.Quotient.mk _ (algebraMap _ _ s0) -
          ι1 (algebraMap A A1 r * IsLocalization.Away.invSelf f ^ k)) := by
      rw [(Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p})).map_sub]
      ring
    rw [hsplit]
    refine Ideal.add_mem _ ((mk_mem_span_mk_pow_iff _ _ _ m).2 h1) ?_
    have hU : IsUnit ((Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p}) (refinementMap C h h)) ^ k) :=
      ((isUnit_refinementMap_self C h).map _).pow k
    refine (Ideal.unit_mul_mem_iff_mem _ hU).1 ?_
    have hs0' : refinementMap C h s' = refinementMap C h h ^ k *
        algebraMap _ (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h)) s0 := by
      have := IsLocalization.mk'_spec (Localization.Away h) s' (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)
      rw [hs'] at this
      simp only [refinementMap, RingHom.comp_apply, ← this, map_mul, map_pow]; ring
    have hinv : Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p}) (refinementMap C h h) ^ k *
        ι1 (IsLocalization.Away.invSelf f) ^ k = 1 := by
      rw [← hι1f, ← mul_pow, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_pow]
    have e : Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p}) (refinementMap C h h) ^ k *
        (Ideal.Quotient.mk _ (algebraMap _ _ s0) -
          ι1 (algebraMap A A1 r * IsLocalization.Away.invSelf f ^ k)) =
        refinementQuotientMap hp hCN C h (Ideal.Quotient.mk _ s' - E.ι r) := by
      rw [map_sub, refinementQuotientMap_mk, ← hι1a, hs0']
      simp only [map_mul, map_pow]
      linear_combination (-(ι1 (algebraMap A A1 r))) * hinv
    rw [e, hry, refinementQuotientMap_mk, map_mul, map_pow, ← refine_monomial hp hCN C h]
    exact (FrobeniusIdealRefinement.mem_span_monomial_pow_iff _ m _).2 ⟨refinementMap C h y, rfl⟩
  have hinj : ∀ (m : ℕ) (r1 : A1), (∃ y, ι1 r1 = Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p})
      ((FrobeniusIdealRefinement.refine hp hCN C h).monomial ^ m * y)) → r1 ∈ (πI.map (algebraMap A A1)) ^ m := by
    rintro m r1 ⟨y, hy⟩
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) r1
    try dsimp only at hr
    have hr' : r1 * algebraMap A A1 (f ^ k) = algebraMap A A1 r := by
      rw [← hr]; exact IsLocalization.mk'_spec A1 r (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
    obtain ⟨sr, hsr⟩ := Ideal.Quotient.mk_surjective (E.ι r)
    have hmem : refinementMap C h sr ∈ Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p} ⊔
        Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).monomial ^ m} := by
      rw [← mk_mem_span_mk_pow_iff]
      have e : Ideal.Quotient.mk (Ideal.span {(FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p}) (refinementMap C h sr) =
          ι1 r1 * ι1 (algebraMap A A1 (f ^ k)) := by
        rw [← map_mul, hr', hι1a, ← hsr, refinementQuotientMap_mk]
      rw [e, hy]
      exact Ideal.mul_mem_right _ _ ((FrobeniusIdealRefinement.mem_span_monomial_pow_iff _ m _).2 ⟨y, rfl⟩)
    obtain ⟨a', ha', b', hb', hab⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hb'
    obtain ⟨a0, ha0⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h) m a)
    obtain ⟨b0, hb0⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h) m b)
    have ea := FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq (FrobeniusIdealRefinement.refinementIdeal C h) hfg a a0 ha0.symm
    have eb := FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq (FrobeniusIdealRefinement.refinementIdeal C h) hfg b b0 hb0.symm
    have hz0T : algebraMap (Localization.Away h) (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))
        (algebraMap S _ sr - a0 * algebraMap S _ (C.definingEquation p) -
          b0 * (algebraMap S (Localization.Away h) C.monomial) ^ m) =
        (a - algebraMap _ _ a0) * (FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p +
          (b - algebraMap _ _ b0) * (FrobeniusIdealRefinement.refine hp hCN C h).monomial ^ m := by
      have e1 : algebraMap (Localization.Away h) (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))
          (algebraMap S _ sr) = refinementMap C h sr := rfl
      have e2 : algebraMap (Localization.Away h) (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))
          (algebraMap S _ (C.definingEquation p)) = (FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p := (refine_definingEquation hp hCN C h).symm
      have e3 : algebraMap (Localization.Away h) (AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C h) (Localization.Away h))
          (algebraMap S _ C.monomial) = (FrobeniusIdealRefinement.refine hp hCN C h).monomial := (refine_monomial hp hCN C h).symm
      rw [map_sub, map_sub, map_mul, map_mul, map_pow, e1, e2, e3, ← hab]; ring
    have hz0m := Ideal.add_mem _ (Ideal.mul_mem_right ((FrobeniusIdealRefinement.refine hp hCN C h).definingEquation p) _ ea)
      (Ideal.mul_mem_right ((FrobeniusIdealRefinement.refine hp hCN C h).monomial ^ m) _ eb)
    rw [← hz0T] at hz0m
    have h0 := FrobeniusIdealRefinement.eval_eq_zero_of_mem_map_pow (FrobeniusIdealRefinement.refinementIdeal C h) hfg _ hz0m
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h0
    have h0' : algebraMap S _ sr - a0 * algebraMap S _ (C.definingEquation p) -
        b0 * (algebraMap S (Localization.Away h) C.monomial) ^ m
        ∈ (FrobeniusIdealRefinement.refinementIdeal C h) ^ m := by simpa [Ideal.smul_eq_mul, Ideal.mul_top] using h0
    have hJL : algebraMap S (Localization.Away h) sr ∈
        (Ideal.span {C.definingEquation p} ⊔ Ideal.span {C.monomial ^ m}).map (algebraMap S (Localization.Away h)) := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_pow]
      have e : algebraMap S (Localization.Away h) sr = (algebraMap S _ sr - a0 * algebraMap S _ (C.definingEquation p) -
          b0 * (algebraMap S (Localization.Away h) C.monomial) ^ m) + a0 * algebraMap S _ (C.definingEquation p) +
          b0 * (algebraMap S (Localization.Away h) C.monomial) ^ m := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.add_mem _ (refinementIdeal_pow_le C h m h0')
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    obtain ⟨⟨⟨j, hj⟩, ⟨_, K1, rfl⟩⟩, hjeq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers h) (S := Localization.Away h)).1 hJL
    rw [← map_mul] at hjeq
    obtain ⟨⟨_, K2, rfl⟩, hc⟩ :=
      (IsLocalization.eq_iff_exists (M := Submonoid.powers h) (S := Localization.Away h)).1 hjeq
    have hJ : h ^ (K2 + K1) * sr ∈ Ideal.span {C.definingEquation p} ⊔ Ideal.span {C.monomial ^ m} := by
      have : h ^ (K2 + K1) * sr = h ^ K2 * j := by
        calc h ^ (K2 + K1) * sr = h ^ K2 * (sr * h ^ K1) := by ring
          _ = h ^ K2 * j := hc
      rw [this]; exact Ideal.mul_mem_left _ _ hj
    have hE : E.ι (f ^ (K2 + K1) * r) ∈
        (Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial}) ^ m := by
      rw [map_mul, map_pow, hfh, ← hsr, ← map_pow, ← map_mul, mk_mem_span_mk_pow_iff]; exact hJ
    obtain ⟨y', hy'⟩ := (FrobeniusIdealRefinement.mem_span_monomial_pow_iff C m _).1 hE
    have hπm := (E.modπ m).2 _ ⟨y', hy'⟩
    have h2 : algebraMap A A1 (f ^ (K2 + K1) * r) ∈ (πI.map (algebraMap A A1)) ^ m := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hπm
    have h3 : algebraMap A A1 (f ^ (K2 + K1) * r) = r1 * algebraMap A A1 (f ^ (K2 + K1 + k)) := by
      rw [map_mul, ← hr', pow_add (f) (K2 + K1) k, map_mul]; ring
    rw [h3] at h2
    have hU : IsUnit (algebraMap A A1 (f ^ (K2 + K1 + k))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow _
    exact (Ideal.mul_unit_mem_iff_mem _ hU).1 h2
  refine ⟨{ ι := ι1, hπ := ?_, modπ := fun m => ⟨hsurj m, hinj m⟩ }, hι1a⟩
  rw [Ideal.map_map, key, ← Ideal.map_map, E.hπ, Ideal.map_span, Set.image_singleton, refinementQuotientMap_mk, refine_monomial]

end

end LogLiftAtBoundaryPoint
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
