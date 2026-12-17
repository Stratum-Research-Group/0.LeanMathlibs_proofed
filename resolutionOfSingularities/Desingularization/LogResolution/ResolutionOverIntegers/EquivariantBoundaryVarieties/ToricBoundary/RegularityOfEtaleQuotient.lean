import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientByFace
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim

universe u

theorem exists_sup_span_eq_maximalIdeal_of_isRegularLocalRing {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (hB : IsRegularLocalRing (R ⧸ I)) :
    ∃ (c' : ℕ) (y : Fin c' → R), I ⊔ Ideal.span (Set.range y) = IsLocalRing.maximalIdeal R ∧
      ringKrullDim (R ⧸ I) = (c' : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal (R ⧸ I)))
  let y' : Fin s.card → R ⧸ I := fun i => (s.equivFin.symm i : R ⧸ I)
  let y : Fin s.card → R := fun i => (Ideal.Quotient.mk_surjective (y' i)).choose
  have hy : ∀ i, Ideal.Quotient.mk I (y i) = y' i :=
    fun i => (Ideal.Quotient.mk_surjective (y' i)).choose_spec
  refine ⟨s.card, y, ?_, ?_⟩
  · have hmax : (IsLocalRing.maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) =
        IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have hrange : Ideal.Quotient.mk I '' Set.range y = (s : Set (R ⧸ I)) := by
      ext x
      simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [hy]
        exact (s.equivFin.symm i).2
      · intro hx
        refine ⟨y (s.equivFin ⟨x, hx⟩), ⟨_, rfl⟩, ?_⟩
        rw [hy]
        simp [y']
    rw [← hmax, ← hspan, ← hrange]
    change I ⊔ Ideal.span (Set.range y) = Ideal.comap _ (Ideal.span _)
    rw [← Ideal.map_span, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← hs]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
