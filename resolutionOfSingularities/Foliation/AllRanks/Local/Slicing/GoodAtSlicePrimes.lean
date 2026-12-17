import Foliation.AllRanks.Local.Slicing.CompletionTransferStatements

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def LogDerivationsSplitOffTransversal : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart), IsCompletionMap P.chart cmp → ∀ (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)),
      IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ (uth : ChartCompletion P.chart), IsCompletionImage P.chart cmp P.sliceElement uth → ∀ (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh → IsFreeFiniteStronglyGood (localizedCompletedLogDerivations P cmp epsh) → IsFreeFiniteStronglyGood (localizedCommutingLogDerivations P cmp Vh epsh)

variable {k Ω}

section Units

variable {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH]
  (jH : P.chart.R →ₐ[k] EH) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω)

theorem twistedEval_eq_of_slice_eq (hj : P.IsSliceMap jH) {z z' : P.chart.R} (h : jH z = jH z') :
    twistedEval P hP hc hVh hu epsh z = twistedEval P hP hc hVh hu epsh z' := by
  have hk : z - z' ∈ RingHom.ker (toSliceRing P jH) := by
    rw [RingHom.mem_ker]
    apply Subtype.ext
    show jH (z - z') = 0
    rw [map_sub, h, sub_self]
  have := ker_toSliceRing_le_ker_twistedEval P jH hP hc hVh hu epsh hj hk
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  exact this

theorem isUnitIn_zb_localizationAt_sliceScaledNormalization (hj : P.IsSliceMap jH) (heps : P.IsContinuousPointExtension cmp epsh) (i : Fin P.chart.r) :
    IsUnitIn (localizationAt (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh)) (P.sliceScaledBoundary jH (.inl i)) := by
  have hR : scaledBoundary P.chart P.boundaryScale (.inl i) ∈ P.chart.R := zs_mem_R P hP _
  have hO : scaledBoundary P.chart P.boundaryScale (.inl i) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := zs_mem_scaledBoundaryNormalization P hP _
  have hzb : P.sliceScaledBoundary jH (.inl i) = jH ⟨_, hR⟩ := sliceMapExtendByZero_apply_of_mem_R P jH hR
  have hmem : jH ⟨_, hR⟩ ∈ P.sliceScaledNormalization jH := ⟨⟨_, hR⟩, hO, rfl⟩
  have hQ := twistedPrimeSharp_isPrime P jH hP hc hVh hu epsh hj
  have hne := twistedEval_boundary_ne_zero P hP hc hVh hu epsh hP heps i hR
  have hnot : (⟨jH ⟨_, hR⟩, hmem⟩ : P.sliceScaledNormalization jH) ∉ twistedPrimeSharp P jH hP hc hVh hu epsh := by
    rw [mem_twistedPrimeSharp]
    rintro ⟨z, hz, hz0⟩
    apply hne
    rw [← twistedEval_eq_of_slice_eq P jH hP hc hVh hu epsh hj hz]
    exact hz0
  have hne0 : jH ⟨_, hR⟩ ≠ 0 := by
    intro h0
    apply hne
    rw [twistedEval_eq_of_slice_eq P jH hP hc hVh hu epsh hj (h0.trans (map_zero jH).symm), map_zero]
  rw [hzb]
  refine ⟨le_localizationAt _ _ hQ hmem, hne0, ?_⟩
  exact (mem_localizationAt_iff _ _ hQ _).2 ⟨1, ⟨_, hmem⟩, hnot, by rw [OneMemClass.coe_one, one_div]⟩

end Units

theorem sliceFoliationGoodAtSlicePrimes_of_transfers (hUp : CompletedLogDerivationsFreeStronglyGood k Ω) (hSplit : LogDerivationsSplitOffTransversal k Ω) (hDown : GoodAtSharpSlicePrime k Ω) (hInd : GoodAtChartSlicePrimeOfSharp k Ω) :
    SliceFoliationGoodAtSlicePrimes k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hc Vh hVh uth hu
  intro Φ epsh heps
  have hT := hUp n ρ E D P hP hGG cmp hc epsh heps
  have hM := hSplit n ρ E D P hP hGG cmp hc Vh hVh uth hu epsh heps hT
  have hDn := hDown n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps hM
  obtain ⟨sbR, hsbR, hGGR⟩ := hInd n ρ E D P hP EH jH hj cmp hc Vh hVh uth hu epsh heps hDn
  obtain ⟨sb, hsb, hGGsh⟩ := hDn
  refine ⟨⟨twistedPrime P jH hP hc hVh hu epsh, twistedPrime_isPrime P jH hP hc hVh hu epsh hj, mem_twistedPrime P jH hP hc hVh hu epsh, sbR, hsbR,
    hGGR⟩, twistedPrimeSharp P jH hP hc hVh hu epsh, twistedPrimeSharp_isPrime P jH hP hc hVh hu epsh hj, mem_twistedPrimeSharp P jH hP hc hVh hu epsh,
    isUnitIn_zb_localizationAt_sliceScaledNormalization P jH hP hc hVh hu epsh hj heps, sb, hsb, hGGsh⟩

end Foliation.AllRanks.Local.Slicing
