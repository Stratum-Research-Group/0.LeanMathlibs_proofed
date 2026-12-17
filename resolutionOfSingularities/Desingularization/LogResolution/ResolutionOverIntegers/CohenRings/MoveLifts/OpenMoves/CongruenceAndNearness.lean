import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def HasValue (Vp : PerfectCompleteValuation p O) {κ K : Type u} [Field κ] [Field K] [Algebra κ K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp κ K) (f : K)
    (c : O) : Prop :=
  ∃ h : f ∈ ζ.R, ζ.η ⟨f, h⟩ = algebraMap O (FractionRing O) c

def CongMod {E : Type*} [CommRing E] {ϖ : O} (ϖ'' : O) (ρ ρ' : E →+* O ⧸ Ideal.span {ϖ}) : Prop :=
  ∀ e, ∃ y : O, Ideal.Quotient.mk _ y = ρ e - ρ' e ∧ y ∈ Ideal.span {ϖ''}

def IsNilpotentMkOfValuationLtOne (Vp : PerfectCompleteValuation p O) : Prop := ∀ ϖ y : O, ϖ ≠ 0 → Vp.v y < 1 →
  IsNilpotent (Ideal.Quotient.mk (Ideal.span {ϖ}) y)

def OpenMoveChangeDvdRadius (Vp : PerfectCompleteValuation p O) : Prop := ∀ (κ K : Type u) [Field κ] [Field K] [Algebra κ K] (A : Subalgebra κ K)
  (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K) (ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp κ K) (T : K), T ∈ A → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsOpenMove Vp A q ζ ζ' →
  (∀ x ∈ A, ∃ c : O, HasValue Vp ζ x c) →
  ∃ r : NNReal, r < 1 ∧ ∀ f ∈ A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A T (q.τ f) f → ∀ c c' t : O, HasValue Vp ζ f c → HasValue Vp ζ' f c' →
    HasValue Vp ζ T t → ∃ d : O, c' - c = t * d ∧ Vp.v d ≤ r

def NearOfReductionCongMod (Vp : PerfectCompleteValuation p O) : Prop := ∀ {n : ℕ} (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
  (J : Finset (Fin n)) (r' : ℕ) (j j' : S →+* WittVector p O) (τ₀ τ₀' ξ : Fin n → O) (ξe : Fin r' → O) (ϖ'' : O)
  (ρ ρ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TorsorAlgebra p C J r' →+* O ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial C ξ}),
  MonicPolynomialsHaveRoots Vp → J ⊆ C.xs → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j' τ₀' →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp C τ₀ ξ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp C τ₀' ξ →
  (∀ l ∈ C.xs, l ∉ J → Vp.v (ξ l) = 1) →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra C J j ξ ξe (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial C ξ) ρ →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra C J j' ξ ξe (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial C ξ) ρ' →
  ϖ'' ∣ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial C ξ → Vp.v ϖ'' < 1 → CongMod ϖ'' ρ ρ' →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C j j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C j j' ≤ Vp.v ϖ''

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
