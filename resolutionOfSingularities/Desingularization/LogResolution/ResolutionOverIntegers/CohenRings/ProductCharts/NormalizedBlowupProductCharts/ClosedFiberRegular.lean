import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PolynomialLocalizationHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup.ClosedFiberRegularity

open IsLocalRing MvPolynomial

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {N : ℕ}

theorem isRegularRing_closedFiber :
    IsRegularRing (MvPolynomial (Fin N) R ⧸ (maximalIdeal R).map (C : R →+* MvPolynomial (Fin N) R)) := by
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : IsRegularRing (R ⧸ maximalIdeal R) := inferInstance
  exact IsRegularRing.of_ringEquiv (quotientEquivQuotientMvPolynomial (maximalIdeal R)).toRingEquiv

theorem exists_generators_closedFiber_of_comap_eq_maximalIdeal (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime] (hP : P.comap C = maximalIdeal R) :
    ∃ (e : ℕ) (a : Fin e → MvPolynomial (Fin N) R), (∀ j, a j ∈ P) ∧
      (P.map (Ideal.Quotient.mk ((maximalIdeal R).map (C : R →+* MvPolynomial (Fin N) R)))).height = e ∧
      ∀ w ∈ P, ∃ v, v ∉ P ∧
        v * w ∈ Ideal.span (Set.range a) ⊔ (maximalIdeal R).map (C : R →+* MvPolynomial (Fin N) R) := by
  classical
  set I0 := (maximalIdeal R).map (C : R →+* MvPolynomial (Fin N) R) with hI0
  set Q := Ideal.Quotient.mk I0 with hQ
  have hQs : Function.Surjective Q := Ideal.Quotient.mk_surjective
  have hle : I0 ≤ P := by
    rw [hI0, Ideal.map_le_iff_le_comap, hP]
  have hker : RingHom.ker Q = I0 := Ideal.mk_ker
  set Pb := P.map Q with hPb
  have hPbP : Pb.IsPrime := Ideal.map_isPrime_of_surjective hQs (by rw [hker]; exact hle)
  have hcomapP : Pb.comap Q = P := by
    rw [hPb, Ideal.comap_map_of_surjective _ hQs, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hle]
  have hreg : IsRegularRing (MvPolynomial (Fin N) R ⧸ I0) := isRegularRing_closedFiber
  set L := Localization.AtPrime Pb
  have hL : IsRegularLocalRing L := isRegularRing_iff.mp hreg Pb
  obtain ⟨G, hGc, hGs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal L).fg_of_isNoetherianRing
  have hdimL : ringKrullDim L = Pb.height := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← IsLocalization.height_under Pb.primeCompl,
      IsLocalization.AtPrime.under_maximalIdeal _ Pb]
  set e := G.card
  have hsurj : ∀ g : L, ∃ p : (MvPolynomial (Fin N) R ⧸ I0) × Pb.primeCompl,
      g * algebraMap (MvPolynomial (Fin N) R ⧸ I0) L (p.2 : MvPolynomial (Fin N) R ⧸ I0) =
        algebraMap (MvPolynomial (Fin N) R ⧸ I0) L p.1 := fun g => IsLocalization.surj Pb.primeCompl g
  choose p hp using hsurj
  let g : Fin e → L := fun j => (G.equivFin.symm j : L)
  let a' : Fin e → MvPolynomial (Fin N) R ⧸ I0 := fun j => (p (g j)).1
  have hgm : ∀ j, g j ∈ maximalIdeal L := fun j => by
    rw [← hGs]; exact Submodule.subset_span (G.equivFin.symm j).2
  have ha'm : ∀ j, algebraMap (MvPolynomial (Fin N) R ⧸ I0) L (a' j) ∈ maximalIdeal L := fun j => by
    rw [← hp]; exact Ideal.mul_mem_right _ _ (hgm j)
  have ha'P : ∀ j, a' j ∈ Pb := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L Pb _).1 (ha'm j)
  let a : Fin e → MvPolynomial (Fin N) R := fun j => (a' j).out
  have hQa : ∀ j, Q (a j) = a' j := fun j => Ideal.Quotient.mk_out _
  have haP : ∀ j, a j ∈ P := fun j => by
    rw [← hcomapP, Ideal.mem_comap, hQa]; exact ha'P j
  set J := Ideal.span (Set.range a') with hJ
  have hmL : maximalIdeal L ≤ J.map (algebraMap (MvPolynomial (Fin N) R ⧸ I0) L) := by
    rw [← hGs, Ideal.map_span, Submodule.span_le]
    intro x hx
    have hx' : x = g (G.equivFin ⟨x, hx⟩) := by simp [g]
    rw [hx']
    obtain ⟨w, hw⟩ := (IsLocalization.map_units L (p (g (G.equivFin ⟨x, hx⟩))).2).exists_right_inv
    set j := G.equivFin ⟨x, hx⟩
    have : g j = algebraMap (MvPolynomial (Fin N) R ⧸ I0) L (a' j) * w := by
      rw [← hp, mul_assoc, hw, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Submodule.subset_span ⟨a' j, ⟨j, rfl⟩, rfl⟩)
  refine ⟨e, a, haP, ?_, ?_⟩
  · have h1 : ((e : ℕ) : WithBot ℕ∞) = Pb.height := by
      rw [← hdimL, ← hL.spanFinrank_maximalIdeal, ← hGc]
    exact_mod_cast h1.symm
  · intro w hw
    have hQw : algebraMap (MvPolynomial (Fin N) R ⧸ I0) L (Q w) ∈ J.map (algebraMap (MvPolynomial (Fin N) R ⧸ I0) L) := by
      apply hmL
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L Pb]
      exact Ideal.mem_map_of_mem _ hw
    obtain ⟨⟨⟨y, hy⟩, t⟩, hyt⟩ := (IsLocalization.mem_map_algebraMap_iff Pb.primeCompl L).1 hQw
    simp only at hyt
    rw [← map_mul, IsLocalization.eq_iff_exists Pb.primeCompl] at hyt
    obtain ⟨c, hc⟩ := hyt
    set v' : MvPolynomial (Fin N) R ⧸ I0 := (c : _) * t with hv'
    have hv'P : v' ∉ Pb := (c * t).2
    obtain ⟨v, hv⟩ := hQs v'
    refine ⟨v, fun hvP => hv'P (by rw [← hv]; exact Ideal.mem_map_of_mem _ hvP), ?_⟩
    have hmem : Q (v * w) ∈ (Ideal.span (Set.range a)).map Q := by
      rw [Ideal.map_span, ← Set.range_comp]
      have : (Q ∘ a) = a' := funext hQa
      rw [this, map_mul, hv, hv']
      have h2 : (c : MvPolynomial (Fin N) R ⧸ I0) * t * Q w = c * y := by rw [← hc]; ring
      rw [h2]
      exact Ideal.mul_mem_left _ _ hy
    have := (Ideal.mem_comap.2 hmem)
    rwa [Ideal.comap_map_of_surjective _ hQs, ← RingHom.ker_eq_comap_bot, hker] at this

end AscendingCharts.BlowupProjection.ProductChartBlowup.ClosedFiberRegularity

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
