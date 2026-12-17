import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ClosedFiberRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup

open IsLocalRing MvPolynomial

universe u

theorem regularParametersAscendToPolynomialLocalization : RegularParametersAscendToPolynomialLocalization.{u} := by
  intro R _ _ N P _ hP s x hx
  classical
  obtain ⟨c, y, hy, hspan, hdim⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_complement_of_isPartOfRegularSystemOfParameters x hx
  obtain ⟨e, a, haP, hht, hgen⟩ := ClosedFiberRegularity.exists_generators_closedFiber_of_comap_eq_maximalIdeal P hP
  have hxm : ∀ l, x l ∈ maximalIdeal R := hx.1
  set B := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.PolynomialLocalization R N P
  have hRB : algebraMap R B = (algebraMap (MvPolynomial (Fin N) R) B).comp C := by
    rw [IsScalarTower.algebraMap_eq R (MvPolynomial (Fin N) R) B, MvPolynomial.algebraMap_eq]
  have hmemR : ∀ r ∈ maximalIdeal R, algebraMap R B r ∈ maximalIdeal B := fun r hr => by
    rw [hRB, RingHom.comp_apply, IsLocalization.AtPrime.to_map_mem_maximal_iff B P]
    rw [← hP] at hr
    exact hr
  let f : Fin s ⊕ (Fin c ⊕ Fin e) → B := Sum.elim (fun l => algebraMap R B (x l))
    (Sum.elim (fun j => algebraMap R B (y j)) (fun j => algebraMap (MvPolynomial (Fin N) R) B (a j)))
  have hf : ∀ i, f i ∈ maximalIdeal B := by
    rintro (l | j | j)
    · exact hmemR _ (hxm l)
    · exact hmemR _ (hy j)
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B P _).2 (haP j)
  have hspanB : Ideal.span (Set.range f) = maximalIdeal B := by
    refine le_antisymm (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hf i)) ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro w hw
    obtain ⟨v, hvP, hvw⟩ := hgen w hw
    have h1 : (Ideal.span (Set.range a) ⊔ (maximalIdeal R).map (C : R →+* MvPolynomial (Fin N) R)).map
        (algebraMap (MvPolynomial (Fin N) R) B) ≤ Ideal.span (Set.range f) := by
      rw [Ideal.map_sup, sup_le_iff, Ideal.map_span, Ideal.map_map, ← hRB, ← hspan, Ideal.map_span]
      constructor
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact Ideal.subset_span ⟨Sum.inr (Sum.inr j), rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨r, (⟨l, rfl⟩ | ⟨j, rfl⟩), rfl⟩
        · exact Ideal.subset_span ⟨Sum.inl l, rfl⟩
        · exact Ideal.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩
    have h2 := h1 (Ideal.mem_map_of_mem _ hvw)
    have hu : IsUnit (algebraMap (MvPolynomial (Fin N) R) B v) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff B P v).2 hvP
    obtain ⟨t, ht⟩ := hu.exists_left_inv
    rw [Ideal.mem_comap]
    have : algebraMap (MvPolynomial (Fin N) R) B w =
        t * algebraMap (MvPolynomial (Fin N) R) B (v * w) := by
      rw [map_mul, ← mul_assoc, ht, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ h2
  let g : Fin s ⊕ (Fin c ⊕ Fin e) → maximalIdeal B := fun i => ⟨f i, hf i⟩
  have hg : Submodule.span B (Set.range g) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal B).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspanB
  have htop : ⊤ ≤ Submodule.span (ResidueField B) (Set.range ((maximalIdeal B).toCotangent ∘ g)) := by
    rw [Set.range_comp, (CotangentSpace.span_image_eq_top_iff).2 hg]
  have hcard : Fintype.card (Fin s ⊕ (Fin c ⊕ Fin e)) ≤
      Module.finrank (ResidueField B) (CotangentSpace B) := by
    have h1 : ringKrullDim B = P.height := by
      rw [← maximalIdeal_height_eq_ringKrullDim, ← IsLocalization.height_under P.primeCompl,
        IsLocalization.AtPrime.under_maximalIdeal _ P]
    have : P.LiesOver (maximalIdeal R) := ⟨by rw [Ideal.under, ← hP]; rfl⟩
    have h2 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) P
    have h3 : ((maximalIdeal R).height : WithBot ℕ∞) = ((s + c : ℕ) : WithBot ℕ∞) := by
      rw [maximalIdeal_height_eq_ringKrullDim, hdim]
    have h4 := ringKrullDim_le_spanFinrank_maximalIdeal (R := B)
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, h1, h2, MvPolynomial.algebraMap_eq, hht] at h4
    have h3' : (maximalIdeal R).height = ((s + c : ℕ) : ℕ∞) := by exact_mod_cast h3
    rw [h3'] at h4
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h5 : ((s + c : ℕ) : ℕ∞) + (e : ℕ∞) = ((s + (c + e) : ℕ) : ℕ∞) := by
      push_cast; ring
    rw [h5] at h4
    exact_mod_cast h4
  have hli := linearIndependent_of_top_le_span_of_card_le_finrank htop hcard
  exact ⟨fun l => hf (Sum.inl l), hli.comp Sum.inl Sum.inl_injective⟩

end AscendingCharts.BlowupProjection.ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
