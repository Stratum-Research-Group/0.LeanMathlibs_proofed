import Foliation.Curves.GlobalStep.BoundsGiveBlowupDivisorFormula
import Foliation.Curves.GlobalStep.LowerBoundAtPrimeDivisorStableIdeals

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section defs
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

def IsCentredConfig (G : GluingSecondBlowupData D X W β) (ν : AddValuation K (WithTop ℤ)) (R R₀ : Subalgebra k K) : Prop :=
  R ∈ G.secondBlowupGlued ∧ ValuationDominates ν (R : Set K) ∧ R ∈ preimageNonGoodLocus D X (normalizedBlowup W G.secondModelIdeal) ∧ R₀ ∈ G.pairData.chiNonnegPart₀ ∧ Dominates R R₀

structure ValuationChartData (G : GluingSecondBlowupData D X W β) (ν : AddValuation K (WithTop ℤ)) (R₀ : Subalgebra k K)
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] where
  chart : KummerChart D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ L
  chart_index_eq : chart.m = G.divisorData.tauMult
  mem_spec_chart : R₀ ∈ spec chart.A
  tauIndex : Fin chart.r
  hτ : ∀ R' ∈ spec chart.A, G.divisorData.Iτ R' = spanIn R' {chart.T tauIndex}
  boundaryIndex : Fin chart.r
  boundaryIdeal_eq : ∀ R' ∈ spec chart.A, G.divisorData.bIdeal R' = spanIn R' {chart.T boundaryIndex}
  iπ : Fin chart.r
  hπA : chart.T iπ ∈ chart.A
  hπ : chart.T iπ ∈ nonUnits R₀
  numFirstGens : ℕ
  firstGens : Fin numFirstGens → K
  firstGens_generate : IsGeneratedOn chart.A G.divisorData.blowupData.mergeCentre (Set.range firstGens)
  numSecondGens : ℕ
  secondGens : Fin numSecondGens → K
  secondGens_generate : IsGeneratedOn chart.A (G.divisorData.blowupData.twistedPowIdeal G.divisorData.deltaDiffIdeal G.divisorData.twistExp) (Set.range secondGens)
  μ : AddValuation L (WithTop ℤ)
  ramificationIndex : ℕ
  ramificationIndex_pos : 0 < ramificationIndex
  restrict_eq_nsmul : ∀ x : K, μ (algebraMap K L x) = ramificationIndex • ν x
  isDivisorial : IsDivisorial k μ
  nonneg_on_integralClosure : ∀ x ∈ chart.A', 0 ≤ μ x

  isUnitIn_off_preimageNonGoodLocus : ∀ R' ∈ spec chart.A, R' ∉ preimageNonGoodLocus D X G.pairData.normalizedBlowup₀ → ∀ i, IsUnitIn R' (chart.T i)

namespace ValuationChartData
variable {G : GluingSecondBlowupData D X W β} {ν : AddValuation K (WithTop ℤ)} {R₀ : Subalgebra k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L)

def tauRoot : L := d.chart.t d.tauIndex

def firstTauIdeal : Set L :=
  ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.firstGens i)))) ^ G.divisorData.tauMult ⊔
    Submodule.span d.chart.A' {algebraMap K L (d.chart.T d.boundaryIndex)} : Submodule d.chart.A' L)

def secondTauIdeal : Set L :=
  ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.secondGens i)))) ^ G.divisorData.tauMult ⊔
    Submodule.span d.chart.A' {algebraMap K L (d.chart.T d.boundaryIndex) ^ G.divisorData.twistExp} : Submodule d.chart.A' L)

def zLocusEquation : L := algebraMap K L (d.chart.T d.iπ)

def ratioElement (e e' : L) : L := d.tauRoot ^ (G.divisorData.tauMult * G.divisorData.deltaDiffMult) * e ^ G.divisorData.twistExp / e'

def IsLeastValuePair (e e' : L) : Prop :=
  e ∈ d.firstTauIdeal ∧ e' ∈ d.secondTauIdeal ∧ e ≠ 0 ∧ e' ≠ 0 ∧ (∀ x ∈ d.firstTauIdeal, d.μ e ≤ d.μ x) ∧ ∀ x ∈ d.secondTauIdeal, d.μ e' ≤ d.μ x

end ValuationChartData

end defs

end

def ValuationChartDataExists : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → ∀ G : GluingSecondBlowupData D X W β,
    ∀ ν : AddValuation K (WithTop ℤ), IsDivisorial k ν → ∀ R R₀ : Subalgebra k K, IsCentredConfig G ν R R₀ →
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L),
      Nonempty (ValuationChartData G ν R₀ L)

def GeneratorValueOfBlowupCentre : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → ∀ G : GluingSecondBlowupData D X W β,
    ∀ ν : AddValuation K (WithTop ℤ), IsDivisorial k ν → ∀ R R₀ : Subalgebra k K, IsCentredConfig G ν R R₀ →
    ∀ e₃ : K, e₃ ≠ 0 → pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L) (e e' : L),
      d.IsLeastValuePair e e' → ∀ T Av Apv : ℤ, d.μ d.tauRoot = T → d.μ e = Av → d.μ e' = Apv →
        0 ≤ Apv - G.divisorData.twistExp * Av ∧
        (G.divisorData.tauMult * G.divisorData.deltaDiffMult) • d.μ (algebraMap K L e₃) =
          ((G.secondMult * min (((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * T) (Apv - G.divisorData.twistExp * Av) : ℤ) : WithTop ℤ)

def RatioAlgebraHasCentreAtPrimeDivisor : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → ∀ G : GluingSecondBlowupData D X W β,
    ∀ ν : AddValuation K (WithTop ℤ), ∀ R R₀ : Subalgebra k K, IsCentredConfig G ν R R₀ →
    IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) R → IsNormalizedValuationOf ν (R : Set K) →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L) (e e' : L),
      d.IsLeastValuePair e e' →
        (0 ≤ d.μ (d.ratioElement e e') → RatioAlgebraHasCentre d.chart.A' d.firstTauIdeal d.secondTauIdeal e e' (d.ratioElement e e') d.zLocusEquation d.μ) ∧
        (0 ≤ d.μ (d.ratioElement e e')⁻¹ → RatioAlgebraHasCentre d.chart.A' d.firstTauIdeal d.secondTauIdeal e e' (d.ratioElement e e')⁻¹ d.zLocusEquation d.μ)

def TDerivationStrictBoundOnIdeals : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → ∀ G : GluingSecondBlowupData D X W β,
    ∀ ν : AddValuation K (WithTop ℤ), ∀ R R₀ : Subalgebra k K, IsCentredConfig G ν R R₀ →
    IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) R → IsNormalizedValuationOf ν (R : Set K) →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L) (e e' : L),
      d.IsLeastValuePair e e' → ∀ T Av Apv : ℤ, d.μ d.tauRoot = T → d.μ e = Av → d.μ e' = Apv →
        Apv - G.divisorData.twistExp * Av < ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * T →
        (∀ x ∈ d.firstTauIdeal, d.μ e < d.μ (d.tauRoot * d.chart.δ x)) ∧ ∀ x ∈ d.secondTauIdeal, d.μ e' < d.μ (d.tauRoot * d.chart.δ x)

def DerivationOrderLowerBoundAtPrimeDivisor : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → ∀ G : GluingSecondBlowupData D X W β,
    ∀ ν : AddValuation K (WithTop ℤ), ∀ R R₀ : Subalgebra k K, IsCentredConfig G ν R R₀ →
    IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) R → IsNormalizedValuationOf ν (R : Set K) →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L) (e e' : L),
      d.IsLeastValuePair e e' → ∀ T Av Apv : ℤ, d.μ d.tauRoot = T → d.μ e = Av → d.μ e' = Apv →
        Apv - G.divisorData.twistExp * Av < ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * T →
        (∀ g : L, g ≠ 0 → d.μ g < d.μ (d.chart.δ g) + T) →
        ∀ g : L, g ≠ 0 → (G.divisorData.tauMult * G.divisorData.deltaDiffMult) • d.μ g ≤
          (G.divisorData.tauMult * G.divisorData.deltaDiffMult) • d.μ (d.chart.δ g) + ((Apv - G.divisorData.twistExp * Av : ℤ) : WithTop ℤ)

def DerivationOrderUpperBoundAtDivisorial : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β → ∀ G : GluingSecondBlowupData D X W β,
    ∀ ν : AddValuation K (WithTop ℤ), IsDivisorial k ν → ∀ R R₀ : Subalgebra k K, IsCentredConfig G ν R R₀ →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L) (e e' : L),
      d.IsLeastValuePair e e' → ∀ T Av Apv : ℤ, d.μ d.tauRoot = T → d.μ e = Av → d.μ e' = Apv →
        (∀ g : L, g ≠ 0 → d.μ g < d.μ (d.chart.δ g) + T) →
        ∃ g : L, g ≠ 0 ∧ (G.divisorData.tauMult * G.divisorData.deltaDiffMult) • d.μ (d.chart.δ g) + ((Apv - G.divisorData.twistExp * Av : ℤ) : WithTop ℤ) ≤
          (G.divisorData.tauMult * G.divisorData.deltaDiffMult) • d.μ g

end Foliation.Curves.GlobalStep
