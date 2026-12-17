import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsInputOfAtlas

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

noncomputable def quotientSpanMapOfLE {A R : Subalgebra k K} (hAR : A ≤ R) (T : K) (hA : T ∈ A) (hR : T ∈ R) :
    A ⧸ Ideal.span {(⟨T, hA⟩ : A)} →ₐ[k] R ⧸ Ideal.span {(⟨T, hR⟩ : R)} :=
  Ideal.quotientMapₐ (I := Ideal.span {(⟨T, hA⟩ : A)}) (J := Ideal.span {(⟨T, hR⟩ : R)})
    (Subalgebra.inclusion hAR) (Ideal.span_le.2 (by
      rintro _ rfl
      exact Ideal.mem_comap.2 (Ideal.subset_span rfl)))

theorem quotientMap_mk {A R : Subalgebra k K} (hAR : A ≤ R) (T : K) (hA : T ∈ A) (hR : T ∈ R) (a : A) :
    quotientSpanMapOfLE hAR T hA hR (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ ⟨a, hAR a.2⟩ := rfl

theorem reductionModT_comp_quotientMap_of_le {A R : Subalgebra k K} (hAR : A ≤ R) (T : K) (hA : T ∈ A) (hR : T ∈ R)
    (p : LocalPresentation k K) (hpT : p.τ T = MvPowerSeries.C T)
    (hpA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f)) (hpR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (p.τ f))
    {E' : Type u} [CommRing E'] (t : E' →+* A ⧸ Ideal.span {(⟨T, hA⟩ : A)})
    (Ψ : E' →+* MvPowerSeries (Fin p.N) E')
    (h : ∀ (a : A) (e : E') (ha : HasCoeffsIn (A : Set K) (p.τ a)), Ideal.Quotient.mk _ a = t e →
      reductionModT A ⟨T, hA⟩ (p.τ a) ha = MvPowerSeries.map t (Ψ e))
    (a : R) (e : E') (ha : HasCoeffsIn (R : Set K) (p.τ a))
    (hae : Ideal.Quotient.mk _ a = ((quotientSpanMapOfLE hAR T hA hR).toRingHom.comp t) e) :
    reductionModT R ⟨T, hR⟩ (p.τ a) ha = MvPowerSeries.map ((quotientSpanMapOfLE hAR T hA hR).toRingHom.comp t) (Ψ e) := by
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (t e)
  have h1 := h a' e (hpA a' a'.2) ha'
  rw [MvPowerSeries.map_comp, RingHom.comp_apply, ← h1]
  have h2 : Ideal.Quotient.mk (Ideal.span {(⟨T, hR⟩ : R)}) a =
      Ideal.Quotient.mk (Ideal.span {(⟨T, hR⟩ : R)}) ⟨a', hAR a'.2⟩ := by
    rw [hae, RingHom.comp_apply, ← ha']; rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h2)
  have hcK : (a : K) = (c : K) * T + a' := by
    have := congrArg (fun x : R => (x : K)) hc
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub] at this
    rw [this]; ring
  ext d
  change Ideal.Quotient.mk _ (⟨coeff d (p.τ a), ha d⟩ : R) =
    quotientSpanMapOfLE hAR T hA hR (Ideal.Quotient.mk _ ⟨coeff d (p.τ a'), hpA a' a'.2 d⟩)
  rw [quotientMap_mk]
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨⟨coeff d (p.τ c), hpR c c.2 d⟩, Subtype.ext ?_⟩)
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub]
  rw [hcK, map_add, map_mul, hpT, map_add, MvPowerSeries.coeff_mul_C]
  ring

theorem comp_quotientMap_coords_mem {A R : Subalgebra k K} (hAR : A ≤ R) {T : K} (hA : T ∈ A) (hT : T ∈ R) {r M : ℕ}
    (X : Fin r → K) (θ : Fin M → K) (Es : Type u) [CommRing Es] [Algebra (IntegralCoordinateRing k r M) Es]
    (u : Es →+* A ⧸ Ideal.span {(⟨T, hA⟩ : A)})
    (hX : ∀ q, ∃ a : A, (a : K) = Sum.elim X θ q ∧
      u (algebraMap (IntegralCoordinateRing k r M) Es (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) :
    (∀ q, ∃ a : R, (a : K) = Sum.elim X θ q ∧
      ((quotientSpanMapOfLE hAR T hA hT).toRingHom.comp u) (algebraMap (IntegralCoordinateRing k r M) Es (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
    ∀ m, ∃ a : R, (a : K) = θ m ∧
      Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range ((quotientSpanMapOfLE hAR T hA hT).toRingHom.comp u) := by
  refine ⟨fun q => ?_, fun m => ?_⟩
  · obtain ⟨a, ha, hu⟩ := hX q
    exact ⟨⟨a, hAR a.2⟩, ha, by rw [RingHom.comp_apply, hu]; rfl⟩
  · obtain ⟨a, ha, hu⟩ := hX (Sum.inr m)
    exact ⟨⟨a, hAR a.2⟩, ha, ⟨_, by rw [RingHom.comp_apply, hu]; rfl⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsInputOfAtlas
