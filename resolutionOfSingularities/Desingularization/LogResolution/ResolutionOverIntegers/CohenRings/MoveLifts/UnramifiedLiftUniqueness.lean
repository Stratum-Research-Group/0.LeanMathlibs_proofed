import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

def FormallyUnramifiedPowerSeriesLiftUnique : Prop := ∀ (P E B : Type u) [CommRing P] [CommRing E] [CommRing B] [Algebra P E]
  [Algebra.FormallyUnramified P E] {σ : Type} [Finite σ] (f g : E →+* MvPowerSeries σ B),
  f.comp (algebraMap P E) = g.comp (algebraMap P E) →
  (∀ x, constantCoeff (f x) = constantCoeff (g x)) → f = g

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

noncomputable def reductionModT {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (T : A) {σ : Type}
    (F : MvPowerSeries σ K) (hF : HasCoeffsIn (A : Set K) F) : MvPowerSeries σ (A ⧸ Ideal.span {T}) :=
  fun d => Ideal.Quotient.mk _ ⟨coeff d F, hF d⟩

def CoeffsInvariantModTOfAdditive (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra k K) (T : A)
  (p q : LocalPresentation k K) (hp : ∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f)) (hq : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
  (P' E' : Type u) [CommRing P'] [CommRing E'] [Algebra P' E'] [Algebra.FormallyUnramified P' E']
  (t : E' →+* A ⧸ Ideal.span {T}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E'),
  q.τ (T : K) = MvPowerSeries.C (T : K) →
  (∀ x : P', ∃ a : A, Ideal.Quotient.mk _ a = t (algebraMap P' E' x) ∧ CoeffsCongrMod A T (q.τ a) a) →
  (∀ (a : A) (e : E'), Ideal.Quotient.mk _ a = t e →
    reductionModT A T (p.τ a) (hp a a.2) = MvPowerSeries.map t (Ψ e)) →
  ∀ (a : A) (e : E'), Ideal.Quotient.mk _ a = t e → ∀ d, CoeffsCongrMod A T (q.τ (coeff d (p.τ a))) (coeff d (p.τ a))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
