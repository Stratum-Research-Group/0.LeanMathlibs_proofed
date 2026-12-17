import Desingularization.RegularLocalRing.RegularLocalRingIsDomain

open IsLocalRing
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity

theorem comap_mk_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal R :=
  haveI := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (K := maximalIdeal (R ⧸ I))
  IsLocalRing.eq_maximalIdeal this

theorem map_mk_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
  rw [← comap_mk_maximalIdeal I, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem isRegularLocalRing_quotient_span_of_independent_mod_sq : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R] (f : Fin n → R),
    (∀ j, f j ∈ maximalIdeal R) →
    (∀ a : Fin n → R, ∑ j, a j * f j ∈ maximalIdeal R ^ 2 → ∀ j, a j ∈ maximalIdeal R) →
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range f)) := by
  intro n
  induction n with
  | zero =>
    intro R _ _ f _ _
    have h : Ideal.span (Set.range f) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq h).trans (RingEquiv.quotientBot R)).symm
  | succ n ih =>
    intro R _ _ f hm hi
    have hx : f 0 ∈ maximalIdeal R := hm 0
    have hx2 : f 0 ∉ maximalIdeal R ^ 2 := by
      intro h
      have h1 := hi (Pi.single 0 1) (by simpa [Pi.single_apply] using h) 0
      rw [Pi.single_eq_same] at h1
      exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal R).ne_top h1
    set I := Ideal.span ({f 0} : Set R) with hI
    have hreg : IsRegularLocalRing (R ⧸ I) := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx hx2
    set J := Ideal.span (Set.range (fun j : Fin n => f j.succ)) with hJ
    have hmap : J.map (Ideal.Quotient.mk I) = Ideal.span (Set.range (fun j : Fin n => Ideal.Quotient.mk I (f j.succ))) := by
      rw [hJ, Ideal.map_span, ← Set.range_comp]; rfl
    have hsup : I ⊔ J = Ideal.span (Set.range f) := by
      rw [hI, hJ, ← Ideal.span_union]
      congr 1
      ext y
      simp only [Set.singleton_union, Set.mem_insert_iff, Set.mem_range]
      constructor
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
      · rintro ⟨j, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) j
    have key := ih (R ⧸ I) (fun j => Ideal.Quotient.mk I (f j.succ))
      (fun j => by rw [← map_mk_maximalIdeal I]; exact Ideal.mem_map_of_mem _ (hm j.succ))
      (by
        intro a ha j
        choose b hb using fun j => Ideal.Quotient.mk_surjective (a j)
        rw [← map_mk_maximalIdeal I, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ha
        obtain ⟨z, hz, hzz⟩ := ha
        have h0 : z - ∑ j, b j * f j.succ ∈ I := by
          rw [← Ideal.Quotient.eq, hzz, map_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hb]
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h0
        have h2 := hi (Fin.cons c b) (by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hc]; simpa using hz) j.succ
        rw [Fin.cons_succ] at h2
        rw [← hb j, ← map_mk_maximalIdeal I]
        exact Ideal.mem_map_of_mem _ h2)
    rw [← hmap] at key
    exact IsRegularLocalRing.of_ringEquiv ((DoubleQuot.quotQuotEquivQuotSup I J).trans (Ideal.quotEquivOfEq hsup))

end Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity
