import Mathlib
namespace Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.RegularSystemsOfQuotients
section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_maximalIdeal_generators_of_regular {R : Type*} [CommRing R] [IsRegularLocalRing R] :
    ∃ (d : ℕ) (w : Fin d → R), Ideal.span (Set.range w) = maximalIdeal R ∧ ringKrullDim R = d := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · have e : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hx
        exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [e]
    exact hspan
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hs]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_regular_system_localization_quotient {B : Type*} [CommRing B] (Q : Ideal B) [Q.IsPrime] (P : Ideal B) [P.IsPrime] (hPQ : P ≤ Q)
    [IsRegularRing (B ⧸ P)] :
    ∃ (d : ℕ) (w' : Fin d → Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q))),
      Ideal.span (Set.range w') = Ideal.map (Ideal.Quotient.mk (P.map (algebraMap B (Localization.AtPrime Q))))
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) ∧
      ringKrullDim (Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q))) = d := by
  set Bq := Localization.AtPrime Q
  set I := P.map (algebraMap B Bq) with hI
  set Qb : Ideal (B ⧸ P) := Q.map (Ideal.Quotient.mk P) with hQb
  have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := by
    rw [Ideal.mk_ker]
    exact hPQ
  have hQbp : Qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : Qb.comap (Ideal.Quotient.mk P) = Q := by
    rw [hQb, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hPQ]
  have hsub : Algebra.algebraMapSubmonoid (B ⧸ P) Q.primeCompl = Qb.primeCompl := by
    ext y
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ h
      apply hx
      have h' : x ∈ Qb.comap (Ideal.Quotient.mk P) := h
      rwa [hcomap] at h'
    · intro hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, fun hx => hy (Ideal.mem_map_of_mem _ hx), rfl⟩
  have hloc : IsLocalization Qb.primeCompl (Bq ⧸ I) := by
    have := (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (B ⧸ P) Q.primeCompl) (Bq ⧸ I))
    rwa [hsub] at this
  let e : (Bq ⧸ I) ≃ₐ[B ⧸ P] Localization.AtPrime Qb := IsLocalization.algEquiv Qb.primeCompl _ _
  have : IsRegularLocalRing (Bq ⧸ I) := IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm
  obtain ⟨d, w, hw, hd⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_maximalIdeal_generators_of_regular (R := Bq ⧸ I)
  refine ⟨d, w, ?_, hd⟩
  rw [hw]
  have hIm : I ≤ maximalIdeal Bq := by
    rw [hI, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hPQ
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.mem_map_of_mem _ ?_
    by_contra hx
    exact hy ((IsLocalRing.notMem_maximalIdeal.1 hx).map _)
  · apply IsLocalRing.le_maximalIdeal
    intro htop
    have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk I)) htop
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hIm, Ideal.comap_top] at h1
    exact (maximalIdeal.isMaximal Bq).ne_top h1

end

end Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.RegularSystemsOfQuotients
