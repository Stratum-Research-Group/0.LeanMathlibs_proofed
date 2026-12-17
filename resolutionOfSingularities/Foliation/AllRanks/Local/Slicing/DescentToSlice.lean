import Foliation.AllRanks.Local.Slicing.SliceToCompletionMap
import Foliation.AllRanks.Local.Slicing.JacobianCriterionFibre
import Foliation.AllRanks.Local.Slicing.AdjointDerivationLemmas
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodFlatBaseChange

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Tower

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
  {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω) (hj : P.IsSliceMap jH)

theorem sharpSliceLocalMap_algebraMap (c : k) :
    sharpSliceLocalMap P jH hP hc hVh hu epsh hj (algebraMap k (sharpSliceLocalRing P jH hP hc hVh hu epsh) c) = algebraMap k (localizedCompletion P.chart epsh) c := by
  have hκ : algebraMap k E c ∈ P.chart.κ := P.chart.κ.algebraMap_mem c
  have hR : algebraMap k E c ∈ P.chart.R := P.chart.R.algebraMap_mem c
  have hO : ((⟨algebraMap k E c, hR⟩ : P.chart.R) : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := (scaledBoundaryNormalization P.chart P.boundaryScale).algebraMap_mem c
  have hz : jH ⟨algebraMap k E c, hR⟩ = algebraMap k EH c := by
    have : (⟨algebraMap k E c, hR⟩ : P.chart.R) = algebraMap k P.chart.R c := rfl
    rw [this, AlgHom.commutes]
  have e1 : algebraMap k (sharpSliceLocalRing P jH hP hc hVh hu epsh) c = ⟨jH ⟨algebraMap k E c, hR⟩, by
      rw [hz]; exact (sharpSliceLocalRing P jH hP hc hVh hu epsh).algebraMap_mem c⟩ := Subtype.ext hz.symm
  rw [e1, sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj _ hO]
  have hcm : cmp ⟨algebraMap k E c, hR⟩ = algebraMap k (ChartCompletion P.chart) c := by
    rw [hc.1 ⟨algebraMap k E c, hκ⟩ hR, MvPowerSeries.algebraMap_apply]
    rfl
  rw [hcm, (completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu).2.2.2.2.1 _ (Derivation.map_algebraMap Vh c)]
  exact (IsScalarTower.algebraMap_apply k (ChartCompletion P.chart) (localizedCompletion P.chart epsh) c).symm

end Tower

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def LocalizedCompletionFlatOverSlice : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ), IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hj : P.IsSliceMap jH),
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh →
      letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
      Module.Flat (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh)

def SliceJacobianDataExists : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ), IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hj : P.IsSliceMap jH),
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh →
      haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
      ∃ (m : ℕ) (y : Fin m → sharpSliceLocalRing P jH hP hc hVh hu epsh) (d : Fin m → Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)),
        Ideal.span (Set.range y) = maximalIdeal (sharpSliceLocalRing P jH hP hc hVh hu epsh) ∧
        ∀ i j, d i (sharpSliceLocalMap P jH hP hc hVh hu epsh hj (y j)) = if i = j then 1 else 0

def SliceLogDerivationsExtend : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (hP : P.IsAdmissible n ρ), IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hj : P.IsSliceMap jH),
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
      (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (uth : ChartCompletion P.chart) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω),
      P.IsContinuousPointExtension cmp epsh → IsFreeFiniteStronglyGood (localizedCommutingLogDerivations P cmp Vh epsh) →
      haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
      letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
      ∃ sb : Fin D.numBoundary → sharpSliceLocalRing P jH hP hc hVh hu epsh, (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
        ∃ ext : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh) →
            Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh),
          GoodLocus.IsDerivationExtension (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext ∧
          GoodLocus.ExtensionMapsIntoMaximalIdeal (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext ∧
          GoodLocus.extendedDerivations (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ext = localizedCommutingLogDerivations P cmp Vh epsh ∧
          Module.Free (sharpSliceLocalRing P jH hP hc hVh hu epsh) (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ∧
          Module.Finite (sharpSliceLocalRing P jH hP hc hVh hu epsh) (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) ∧
          ∀ X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb,
            ∀ Y ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb,
              ⁅X, Y⁆ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb

theorem goodAtSharpSlicePrime_of_parts (hF : LocalizedCompletionFlatOverSlice k Ω) (hD : SliceJacobianDataExists k Ω) (hM : SliceLogDerivationsExtend k Ω) : GoodAtSharpSlicePrime k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hc Vh hVh uth hu epsh heps hMB
  haveI hOl := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  haveI := isRegularLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  letI iOB : Algebra (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
  haveI : IsScalarTower k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    IsScalarTower.of_algebraMap_eq fun c => (sharpSliceLocalMap_algebraMap P jH hP hc hVh hu epsh hj c).symm
  haveI : IsLocalHom (algebraMap (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh)) :=
    sharpSliceLocalMap_isLocalHom P jH hP hc hVh hu epsh hj
  haveI : Module.Flat (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    hF n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps
  obtain ⟨m, y, d, hspan, hd⟩ := hD n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps
  have hFib := isRegularLocalRing_fibre_of_dual_derivations (k := k) m y hspan d hd
  obtain ⟨sb, hsb, ext, hext, hH, hspanEq, hfree, hfin, hinv⟩ :=
    hM n ρ E D P hP hGG EH jH hj cmp hc Vh hVh uth hu epsh heps hMB
  have hSG := (GoodLocus.isStronglyGood_extendedDerivations_iff_of_flat_regularFibre k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) hFib
    (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) sb) hfree hfin hinv ext hext hH).1
  rw [hspanEq] at hSG
  exact ⟨sb, hsb, hOl, hfree, hfin, hSG hMB.2.2⟩

end Foliation.AllRanks.Local.Slicing
