import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ExpansionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedOpenOfGenerated
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

namespace ExpansionCongruence

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_of_mem_spec {A : Subalgebra k K} {R : Subalgebra k K} (hR : R ∈ spec A) {x : K} (hx : x ∈ A) : x ∈ R := by
  obtain ⟨P, _, rfl⟩ := hR
  exact Algebra.subset_adjoin (Or.inl hx)

theorem expansion_radius_eq_C {r : ℕ} {C : MixedCoordinates K r} {T : K} {p : LocalPresentation k K} (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation C T p) :
    p.τ T = MvPowerSeries.C T := by
  have := p.apply_radius
  rwa [hp.1] at this

theorem coeffsCongrMod_expansion_coords {r : ℕ} {C : MixedCoordinates K r} {T : K} {p : LocalPresentation k K} (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation C T p) (R : Subalgebra k K) :
    ∀ q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (p.τ (Sum.elim C.X C.θ q)) (Sum.elim C.X C.θ q) := by
  obtain ⟨_, _, e, hX, hθ, _⟩ := hp
  rintro (l | m)
  · exact coeffsCongrMod_of_eq_C (hX l)
  · exact coeffsCongrMod_of_eq_C_add_C_mul (hasCoeffsIn_X _) (hθ m)

theorem coeffsCongrMod_expansion_of_mem_range {r M E : ℕ} {X : Fin r → K} {θ : Fin M → K} {ω : Fin E → K} (R : Subalgebra k K) (T : K)
    (hT : T ∈ R) (p : LocalPresentation k K) (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (⟨M, E, X, θ, ω⟩ : MixedCoordinates K r) T p) (hpR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (p.τ f)) (E' : Type u) [CommRing E']
    [Algebra (IntegralCoordinateRing k r M) E'] [Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E']
    (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)})
    (hv : ∀ q, ∃ a : R, (a : K) = Sum.elim X θ q ∧
      σ (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a)
    (y : K) (hy : ∃ a : R, (a : K) = y ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (p.τ y) y := by
  have hpT := expansion_radius_eq_C hp
  have hP := exists_coeffsCongrMod_of_forall_X R ⟨T, hT⟩ p hpR hpT E' σ (fun q => by
    obtain ⟨a, ha, hσ⟩ := hv q
    exact ⟨a, hσ, by rw [ha]; exact coeffsCongrMod_expansion_coords hp R q⟩)
  obtain ⟨a, rfl, e, he⟩ := hy
  exact unramifiedRigidityModT k K R ⟨T, hT⟩ p hpR (IntegralCoordinateRing k r M) E' σ hpT hP a ⟨e, he⟩

theorem coeffsCongrMod_expansion_coeff_of_mem_range {r M E : ℕ} {X : Fin r → K} {θ : Fin M → K} {ω : Fin E → K} (R : Subalgebra k K) (T : K)
    (hT : T ∈ R) (p q : LocalPresentation k K) (hpR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (p.τ f))
    (hq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (⟨M, E, X, θ, ω⟩ : MixedCoordinates K r) T q)
    (hqR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (q.τ f)) (E' : Type u) [CommRing E']
    [Algebra (IntegralCoordinateRing k r M) E'] [Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E']
    (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E')
    (hv : ∀ q, ∃ a : R, (a : K) = Sum.elim X θ q ∧
      tl (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a)
    (hadd : ∀ (a : R) (e : E') (ha : HasCoeffsIn (R : Set K) (p.τ a)), Ideal.Quotient.mk _ a = tl e →
        reductionModT R ⟨T, hT⟩ (p.τ a) ha = MvPowerSeries.map tl (Ψ e))
    (y : K) (hy : ∃ a : R, (a : K) = y ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range tl) :
    ∀ d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R T (q.τ (coeff d (p.τ y))) (coeff d (p.τ y)) := by
  have hqT := expansion_radius_eq_C hq
  have hP := exists_coeffsCongrMod_of_forall_X R ⟨T, hT⟩ q hqR hqT E' tl (fun j => by
    obtain ⟨a, ha, hσ⟩ := hv j
    exact ⟨a, hσ, by rw [ha]; exact coeffsCongrMod_expansion_coords hq R j⟩)
  obtain ⟨a, rfl, e, he⟩ := hy
  exact coeffsInvariantModTOfAdditive k K R ⟨T, hT⟩ p q hpR hqR (IntegralCoordinateRing k r M) E' tl Ψ hqT hP
    (fun a e h => hadd a e (hpR a a.2) h) a e he.symm

theorem isGeneratedByInvariantModT_of_formallyUnramified {r M E : ℕ} {X : Fin r → K} {θ : Fin M → K} {ω : Fin E → K} (A : Subalgebra k K) (T : K)
    (hT : T ∈ A) (p : LocalPresentation k K) (hp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (⟨M, E, X, θ, ω⟩ : MixedCoordinates K r) T p)
    (hpA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f)) (E' : Type u) [CommRing E'] [Algebra (IntegralCoordinateRing k r M) E'] [Algebra k E']
    [Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E']
    (s : E' →ₐ[k] A ⧸ Ideal.span {(⟨T, hT⟩ : A)})
    (hv : ∀ q, ∃ a : A, (a : K) = Sum.elim X θ q ∧
      s (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a)
    (hres : IsGeneratedModTUpToUnits A ⟨T, hT⟩ ω (Set.range s)) :
    TiltFrameReduction.IsGeneratedByInvariantModT A (⟨M, E, X, θ, ω⟩ : MixedCoordinates K r) T p := by
  have hpT := expansion_radius_eq_C hp
  have hP := exists_coeffsCongrMod_of_forall_X A ⟨T, hT⟩ p hpA hpT E' s.toRingHom (fun j => by
    obtain ⟨a, ha, hσ⟩ := hv j
    exact ⟨a, hσ, by rw [ha]; exact coeffsCongrMod_expansion_coords hp A j⟩)
  exact mixedOpenOfGeneratedModT k K A (⟨M, E, X, θ, ω⟩ : MixedCoordinates K r) ⟨T, hT⟩ p hpA (IntegralCoordinateRing k r M) E' s hpT hP hres

end ExpansionCongruence

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionCongruence in
theorem mixedChartLiftDataCompatible_of_adaptedToChartOfInvariantModT (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : TiltFrameReduction.AdaptedToChartOfInvariantModT k) : MixedChartLiftDataCompatible k := by
  intro K _ _ j F I
  have hEq := mixedPresentationHasCoeffsInChart k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i l R hR p hp a
    have hT := mem_of_mem_spec hR.1 (I.T_mem i)
    obtain ⟨E', _, _, _, σ, hv, hθ⟩ := I.ovlA i l R hR hT
    exact coeffsCongrMod_expansion_of_mem_range R I.T hT p hp ((hEq K (I.A l) _ I.T p (I.chart l).1 (I.etale l).1 (I.sep l).1 (I.T_mem l)
      hp).2 R hR.2) E' σ hv _ (hθ a)
  · intro i l R hR p hp a
    have hT := mem_of_mem_spec hR.1 (I.T_mem i)
    obtain ⟨E', _, _, _, σ, hv, hθ⟩ := I.ovlB i l R hR hT
    exact coeffsCongrMod_expansion_of_mem_range R I.T hT p hp ((hEq K (I.A l) _ I.T p (I.chart l).1 (I.etale l).2 (I.sep l).2 (I.T_mem l)
      hp).2 R hR.2) E' σ hv _ (hθ a)
  · intro i p hp
    refine hA K (I.A i) _ I.T p (I.chart i).1 (I.etale i).1 (I.sep i).1 (I.T_mem i) I.T_ne hp ?_
    exact isGeneratedByInvariantModT_of_formallyUnramified (I.A i) I.T (I.T_mem i) p hp ((hEq K (I.A i) _ I.T p (I.chart i).1 (I.etale i).1 (I.sep i).1
      (I.T_mem i) hp).1) (I.Esh i) (I.s i) (fun q => by rcases q with l | m; exacts [I.s_X i l, I.s_θ i m]) (I.lcA i)
  · intro i p hp
    refine hA K (I.A i) _ I.T p (I.chart i).1 (I.etale i).2 (I.sep i).2 (I.T_mem i) I.T_ne hp ?_
    exact isGeneratedByInvariantModT_of_formallyUnramified (I.A i) I.T (I.T_mem i) p hp ((hEq K (I.A i) _ I.T p (I.chart i).1 (I.etale i).2 (I.sep i).2
      (I.T_mem i) hp).1) (I.Esh i) (I.t i) (fun q => by rcases q with l | m; exacts [I.t_X i l, I.t_θ i m]) (I.lcB i)
  · intro i l R hR p q hp hq a d
    have hT := mem_of_mem_spec hR.1 (I.T_mem i)
    obtain ⟨E', _, _, _, tl, Ψ, hv, hθ, hadd⟩ := I.addF i l R hR hT p hp
    exact coeffsCongrMod_expansion_coeff_of_mem_range R I.T hT p q ((hEq K (I.A i) _ I.T p (I.chart i).1 (I.etale i).1 (I.sep i).1 (I.T_mem i)
      hp).2 R hR.1) hq ((hEq K (I.A l) _ I.T q (I.chart l).1 (I.etale l).2 (I.sep l).2 (I.T_mem l) hq).2 R hR.2)
      E' tl Ψ hv hadd _ (hθ a) d

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
