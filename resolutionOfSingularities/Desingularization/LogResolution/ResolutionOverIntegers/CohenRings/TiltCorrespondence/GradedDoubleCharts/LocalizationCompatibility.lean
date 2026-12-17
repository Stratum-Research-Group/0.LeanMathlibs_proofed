import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousPrincipalOpensBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondencePreservesUnits (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (n : ℕ) (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : S →+* O),
    IsDistinguished V (j (C.definingEquation p)) → Corresponds V C j τ → ∀ s : S, IsUnit (j s) ↔ IsUnit (τ s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.LiftTiltCompatibleWithLocalization (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S) (hle : D.R ≤ D'.R) (hleb : D.Rb ≤ D'.Rb),
    IsUnit (loc h) →
    (∀ (M : ℕ) (s : D'.S), ∃ (a : D.S) (k : ℕ), s * loc h ^ k - loc a ∈ D'.C.completionIdeal ^ M) →
    (∀ a : D.S, loc a = 0 → ∀ M : ℕ, ∃ k : ℕ, h ^ k * a ∈ D.C.completionIdeal ^ M) →
    (∀ (M : ℕ) (a : D.S), loc a ∈ D'.C.completionIdeal ^ M → ∃ k : ℕ, h ^ k * a ∈ D.C.completionIdeal ^ M) →
    loc (D.C.definingEquation p) = D'.C.definingEquation p → ((D'.πR : D'.R) : K) = ((D.πR : D.R) : K) → ((D'.πRb : D'.Rb) : Kb) = ((D.πRb : D.Rb) : Kb) →
    (∃ e : D.C.xs ≃ D'.C.xs, ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1) →
    (∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      D'.ι (Subalgebra.inclusion hle x) = Ideal.Quotient.mk _ (loc s)) →
    (∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      D'.ιb (Subalgebra.inclusion hleb x) = Ideal.Quotient.mk _ (loc s)) →
    (∀ (P : UntiltPoint V Λ K t) (j' : D'.S →+* WittVector p O), D'.IsChartLift V P j' → D.IsChartLift V P (j'.comp loc)) ∧
    (∀ (τP : TiltPoint V kb Kb) (τ' : D'.S →+* O), D'.IsChartForm V τP τ' → D.IsChartForm V τP (τ'.comp loc)) ∧
    (∀ (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O), D.IsChartLift V P j →
      (∀ x : D'.R, ∃ hx : (x : K) ∈ P.R, P.η ⟨(x : K), hx⟩ ∈ Set.range (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))) →
      ∃ j', D'.IsChartLift V P j' ∧ j'.comp loc = j) ∧
    (∀ (τP : TiltPoint V kb Kb) (τ : D.S →+* O), D.IsChartForm V τP τ →
      (∀ x : D'.Rb, ∃ hx : (x : Kb) ∈ τP.R, τP.η ⟨(x : Kb), hx⟩ ∈ Set.range (algebraMap O (FractionRing O))) →
      ∃ τ', D'.IsChartForm V τP τ' ∧ τ'.comp loc = τ) ∧
    (∀ (j' : D'.S →+* WittVector p O) (τ' : D'.S →+* O), Corresponds V D'.C j' τ' ↔ Corresponds V D.C (j'.comp loc) (τ'.comp loc))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
