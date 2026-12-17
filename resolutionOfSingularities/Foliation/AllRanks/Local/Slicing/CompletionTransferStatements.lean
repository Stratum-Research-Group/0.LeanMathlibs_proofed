import Foliation.AllRanks.Local.Slicing.LocalizedCompletion
import Foliation.AllRanks.Local.Slicing.SliceFlatDerivations
import Foliation.AllRanks.Local.GoodLocus.TransversalField

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

instance instIsPrimeKerOfNormedField {C : RationalChart D} (epsh : ChartCompletion C →+* Ω) : (RingHom.ker epsh).IsPrime := RingHom.ker_isPrime epsh

noncomputable abbrev localizedCompletion (C : RationalChart D) (epsh : ChartCompletion C →+* Ω) : Subalgebra k (PowerSeriesFractionField (ChartVars C) C.κ) := powerSeriesLocalization k (RingHom.ker epsh)

noncomputable def localizedCompletedLogDerivations (P : SliceChoices D) (cmp : P.chart.R →+* ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) :
    Submodule (localizedCompletion P.chart epsh) (Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)) :=
  Submodule.span (localizedCompletion P.chart epsh)
    {X | ∃ θ ∈ P.chartFoliationLogDerivations, ∃ θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart cmp θ θh ∧ X = localizedDerivation _ θh}

noncomputable def localizedCommutingLogDerivations (P : SliceChoices D) (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (epsh : ChartCompletion P.chart →+* Ω) :
    Submodule (localizedCompletion P.chart epsh) (Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)) :=
  Submodule.span (localizedCompletion P.chart epsh) {X | ∃ Y ∈ P.flowInvariantDerivations cmp Vh, X = localizedDerivation _ Y}

def IsFreeFiniteStronglyGood {O : Type*} [CommRing O] [IsLocalRing O] [Algebra k O] (M : Submodule O (Derivation k O O)) : Prop :=
  Module.Free O M ∧ Module.Finite O M ∧ IsStronglyGood M

variable (k Ω)

def CompletedLogDerivationsFreeStronglyGood : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
    ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
      IsFreeFiniteStronglyGood (localizedCompletedLogDerivations P cmp epsh)

def GoodAtSharpSlicePrime : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ), IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh → IsFreeFiniteStronglyGood (localizedCommutingLogDerivations P cmp Vh epsh) →
      ∃ sb : Fin D.numBoundary → localizationAt (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh), (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
        IsFreeStronglyGoodAt (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh)) sb

def GoodAtChartSlicePrimeOfSharp : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ),
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh →
      (∃ sb : Fin D.numBoundary → localizationAt (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh), (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
        IsFreeStronglyGoodAt (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh)) sb) →
      ∃ sb : Fin D.numBoundary → localizationAt (P.sliceRing jH) (twistedPrime P jH hP hc hVh hu epsh), (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
        IsFreeStronglyGoodAt (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceRing jH) (twistedPrime P jH hP hc hVh hu epsh)) sb

end Foliation.AllRanks.Local.Slicing
