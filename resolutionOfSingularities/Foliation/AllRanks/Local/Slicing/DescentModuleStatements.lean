import Foliation.AllRanks.Local.Slicing.DescentToSlice

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceTangentExtends : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ), IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hj : P.IsSliceMap jH),
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh →
      haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
      letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
      ∃ sb : Fin D.numBoundary → sharpSliceLocalRing P jH hP hc hVh hu epsh, (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
        ∃ ext : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh) →
            Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh),
          GoodLocus.IsDerivationExtension (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext ∧
          GoodLocus.extendedDerivations (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext = localizedCommutingLogDerivations P cmp Vh epsh ∧
          (∀ X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb, ext X ∈ localizedCommutingLogDerivations P cmp Vh epsh) ∧
          ∀ X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb,
            ∀ Y ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb,
              ⁅X, Y⁆ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb

def SliceExtensionContinuous : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ), IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hj : P.IsSliceMap jH),
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh →
      haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
      letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
      ∀ (sb : Fin D.numBoundary → sharpSliceLocalRing P jH hP hc hVh hu epsh), (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) →
        ∀ ext : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh) →
            Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh),
          GoodLocus.IsDerivationExtension (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext →
          (∀ X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb, ext X ∈ localizedCommutingLogDerivations P cmp Vh epsh) →
          GoodLocus.ExtensionMapsIntoMaximalIdeal (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext

def SliceTangentFree : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ), IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hj : P.IsSliceMap jH),
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh → IsFreeFiniteStronglyGood (localizedCommutingLogDerivations P cmp Vh epsh) →
      haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
      letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
      ∀ (sb : Fin D.numBoundary → sharpSliceLocalRing P jH hP hc hVh hu epsh), (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) →
        ∀ ext : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh) →
            Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh),
          GoodLocus.IsDerivationExtension (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext →
          GoodLocus.extendedDerivations (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext = localizedCommutingLogDerivations P cmp Vh epsh →
          Module.Free (sharpSliceLocalRing P jH hP hc hVh hu epsh) (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ∧
          Module.Finite (sharpSliceLocalRing P jH hP hc hVh hu epsh) (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb)

theorem sliceLogDerivationsExtend_of_sliceTangent (h1 : SliceTangentExtends k Ω) (h2 : SliceExtensionContinuous k Ω) (h3 : SliceTangentFree k Ω) :
    SliceLogDerivationsExtend k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hc Vh hVh uth hu epsh heps hMB
  obtain ⟨sb, hsb, ext, hext, hspan, hmem, hinv⟩ := h1 n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps
  have hH := h2 n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps sb hsb ext hext hmem
  obtain ⟨hfree, hfin⟩ := h3 n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps hMB sb hsb ext hext hspan
  exact ⟨sb, hsb, ext, hext, hH, hspan, hfree, hfin, hinv⟩

end Foliation.AllRanks.Local.Slicing
