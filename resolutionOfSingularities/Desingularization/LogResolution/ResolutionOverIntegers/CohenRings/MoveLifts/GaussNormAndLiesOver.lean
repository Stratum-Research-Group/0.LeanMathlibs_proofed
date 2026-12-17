import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsPowerSeriesEval (V : PerfectCompleteValuation p O) {N : ℕ} (a : Fin N → O) (ψ : MvPowerSeries (Fin N) O →+* O) : Prop :=
  (∀ i, ψ (MvPowerSeries.X i) = a i) ∧ (∀ c, ψ (MvPowerSeries.C c) = c) ∧
  ∀ (n : ℕ) (F : MvPowerSeries (Fin N) O), (∀ d : Fin N →₀ ℕ, ∑ i, d i < n → coeff d F = 0) →
    V.v (ψ F) ≤ (Finset.univ.sup fun i => V.v (a i)) ^ n

def IsOpenMove {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (V : PerfectCompleteValuation p O) (A : Subalgebra kb K)
    (q : LocalPresentation kb K) (ζ ζ' : TiltPoint V kb K) : Prop :=
  A ≤ ζ.R ∧ A ≤ ζ'.R ∧ (∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) ∧
  ∃ (a : Fin q.N → O) (ψ : MvPowerSeries (Fin q.N) O →+* O), (∀ i, V.v (a i) < 1) ∧ IsPowerSeriesEval V a ψ ∧
    ∀ f (_ : f ∈ A), ∃ c : MvPowerSeries (Fin q.N) O,
      (∀ d (hd : coeff d (q.τ f) ∈ ζ.R), ζ.η ⟨coeff d (q.τ f), hd⟩ = algebraMap O (FractionRing O) (coeff d c)) ∧
      ∀ hf' : f ∈ ζ'.R, ζ'.η ⟨f, hf'⟩ = algebraMap O (FractionRing O) (ψ c)

def TiltPointRestriction.IsRestriction {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
    {V : PerfectCompleteValuation p O} (ι : Kb →ₐ[kb] K) (ζ : TiltPoint V kb K) (τP : TiltPoint V kb Kb) : Prop :=
  τP.R = ζ.R.comap ι ∧ ∀ x (hx : x ∈ τP.R) (hx' : ι x ∈ ζ.R), τP.η ⟨x, hx⟩ = ζ.η ⟨ι x, hx'⟩

def UntiltPointRestriction.IsRestriction {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
    {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O} (ι : K →ₐ[Λ] K') (P' : UntiltPoint V Λ K' t) (P : UntiltPoint V Λ K t) : Prop :=
  ∃ h : P.ξ = P'.ξ, P.R = P'.R.comap ι ∧
    ∀ x (hx : x ∈ P.R) (hx' : ι x ∈ P'.R), (P.η ⟨x, hx⟩ : UntiltField V P.ξ) = cast (congrArg (UntiltField V) h.symm) (P'.η ⟨ι x, hx'⟩)

def LiesOver {Λ KV K' kb Kb K : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field K'] [Algebra Λ K']
    [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {m : ℕ} {t : Fin m → Λ}
    {V : PerfectCompleteValuation p O} {jj : ℕ} (T : CompletionTiltPair V Λ K' kb Kb t jj) (iV : KV →ₐ[Λ] K') (ib : Kb →ₐ[kb] K) (ζ : TiltPoint V kb K)
    (P : UntiltPoint V Λ KV t) : Prop :=
  ∃ (P' : UntiltPoint V Λ K' t) (τP : TiltPoint V kb Kb), UntiltPointRestriction.IsRestriction iV P' P ∧ TiltPointRestriction.IsRestriction ib ζ τP ∧ T.Corresponds P' τP

def LiesOverSeminormPoint {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {V : PerfectCompleteValuation p O} (τ : TiltPoint V kb K)
    (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K) : Prop :=
  w.R = τ.R ∧ ∀ f, w.v f = τ.seminorm f

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
