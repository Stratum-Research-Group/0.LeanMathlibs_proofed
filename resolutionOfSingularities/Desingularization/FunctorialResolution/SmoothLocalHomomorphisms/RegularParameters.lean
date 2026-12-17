import Desingularization.FunctorialResolution.RegularityAlongSmooth.BaseAndFiberCriterion
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Mathlib
namespace Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.RegularParameters
open IsLocalRing

universe u

section

private theorem exists_parameters_of_regular_closed_fiber {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    ∃ (e : ℕ) (w : Fin e → B), Ideal.span ((algebraMap A B '' (maximalIdeal A : Set A)) ∪ Set.range w) =
      maximalIdeal B ∧ ringKrullDim B = ringKrullDim A + e := by
  let I : Ideal B := (maximalIdeal A).map (algebraMap A B)
  let F := B ⧸ I
  let mk : B →+* F := Ideal.Quotient.mk I
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have hMB : maximalIdeal B = (maximalIdeal F).comap mk :=
    (eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective mk hmk)).symm
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal F))
  have hsurj : ∀ x : F, ∃ y : B, mk y = x := hmk
  choose lift hlift using hsurj
  let w : Fin s.card → B := fun i => lift (s.equivFin.symm i)
  have hw : Set.range (fun i => mk (w i)) = (s : Set F) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; simp only [w, hlift]; exact (s.equivFin.symm i).2
    · intro hx; refine ⟨s.equivFin ⟨x, hx⟩, ?_⟩; simp [w, hlift]
  refine ⟨s.card, w, ?_, ?_⟩
  · have h1 : Ideal.span (algebraMap A B '' (maximalIdeal A : Set A)) = I := rfl
    have hm : maximalIdeal F = (Ideal.span (Set.range w)).map mk := by
      rw [Ideal.map_span, ← hspan, ← hw, ← Set.range_comp]; rfl
    rw [Ideal.span_union, h1, hMB, hm, Ideal.comap_map_of_surjective _ hmk, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_comm]
  · have hF2 : (maximalIdeal B).map mk = maximalIdeal F := by
      rw [hMB]; exact Ideal.map_comap_of_surjective mk hmk _
    have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)
    change (maximalIdeal B).height = (maximalIdeal A).height + ((maximalIdeal B).map mk).height at hh
    rw [hF2] at hh
    have hr := hF.spanFinrank_maximalIdeal
    have h3 : ((maximalIdeal F).height : WithBot ℕ∞) = (s.card : WithBot ℕ∞) := by
      rw [maximalIdeal_height_eq_ringKrullDim, ← hr, hs]
    rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, hh]
    push_cast
    rw [h3]

private theorem span_union_range_mul_units {B : Type u} [CommRing B] (X : Set B) {e : ℕ} (w w' u : Fin e → B)
    (hu : ∀ i, IsUnit (u i)) (h : ∀ i, w' i = w i * u i) :
    Ideal.span (X ∪ Set.range w') = Ideal.span (X ∪ Set.range w) := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro x (hx | ⟨i, rfl⟩)
  · exact Ideal.subset_span (Or.inl hx)
  · rw [h i]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  · exact Ideal.subset_span (Or.inl hx)
  · obtain ⟨v, hv⟩ := hu i
    have : w i = w' i * ↑v⁻¹ := by rw [h i, ← hv, mul_assoc, Units.mul_inv, mul_one]
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.flat_and_regular_parameters_of_smooth {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] (ψ : R →+* S)
    (hψ : ψ.Smooth) (P : Ideal S) [P.IsPrime] :
    (Localization.localRingHom (P.comap ψ) P ψ rfl).Flat ∧
    ∃ (e : ℕ) (w : Fin e → S), Ideal.span (((Localization.localRingHom (P.comap ψ) P ψ rfl) ''
      (IsLocalRing.maximalIdeal (Localization.AtPrime (P.comap ψ)) : Set _)) ∪
      Set.range (fun i => algebraMap S (Localization.AtPrime P) (w i))) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
    ringKrullDim (Localization.AtPrime P) = ringKrullDim (Localization.AtPrime (P.comap ψ)) + e := by
  letI := ψ.toAlgebra
  have : Algebra.Smooth R S := hψ
  have : P.LiesOver (P.comap ψ) := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver (P.comap ψ) P
  have hmap : algebraMap (Localization.AtPrime (P.comap ψ)) (Localization.AtPrime P) =
      Localization.localRingHom (P.comap ψ) P ψ rfl := rfl
  have hψf : ψ.Flat := show Module.Flat R S from inferInstance
  have hflat : (Localization.localRingHom (P.comap ψ) P ψ rfl).Flat := RingHom.Flat.localRingHom hψf P _ rfl
  have : Module.Flat (Localization.AtPrime (P.comap ψ)) (Localization.AtPrime P) := hflat
  have : IsLocalHom (algebraMap (Localization.AtPrime (P.comap ψ)) (Localization.AtPrime P)) := by
    rw [hmap]; infer_instance
  have : IsNoetherianRing (Localization.AtPrime (P.comap ψ)) :=
    IsLocalization.isNoetherianRing (P.comap ψ).primeCompl _ inferInstance
  have : IsNoetherianRing (Localization.AtPrime P) := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.noetherian_localization_of_smooth (P.comap ψ) P
  obtain ⟨q, hq⟩ := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.exists_fiber_prime (P.comap ψ) P
  obtain ⟨eq⟩ := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.fiber_localization_equiv (P.comap ψ) P q.asIdeal hq
  have := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.regular_of_smooth_over_field _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber (P.comap ψ).ResidueField ((P.comap ψ).Fiber S) q.asIdeal
  have hF := IsRegularLocalRing.of_ringEquiv eq
  obtain ⟨e, w0, hspan, hdim⟩ := exists_parameters_of_regular_closed_fiber hF
  refine ⟨hflat, ?_⟩
  choose st hst using fun i =>
    IsLocalization.mk'_surjective (M := P.primeCompl) (S := Localization.AtPrime P) (w0 i)
  refine ⟨e, fun i => (st i).1, ?_, hdim⟩
  rw [← hmap, ← hspan]
  refine span_union_range_mul_units _ _ _ (fun i => algebraMap S (Localization.AtPrime P) (st i).2)
    (fun i => IsLocalization.map_units (Localization.AtPrime P) (st i).2) (fun i => ?_)
  have h := hst i
  simp only at h
  rw [← h, IsLocalization.mk'_spec]

end

end Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.RegularParameters
