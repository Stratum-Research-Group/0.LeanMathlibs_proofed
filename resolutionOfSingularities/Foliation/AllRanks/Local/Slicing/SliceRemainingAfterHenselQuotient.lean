import Foliation.AllRanks.Local.Slicing.SliceFromRemainingConjuncts
import Foliation.AllRanks.Local.Slicing.SliceTranscendenceDegree
import Foliation.AllRanks.Local.Slicing.SliceDerivationsGenerate
import Foliation.AllRanks.Local.Slicing.SliceLocalIndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceRemainingConjunctsAfterHenselQuotient : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →

    (Module.finrank (P.sliceField jH) (P.sliceFoliation jH) = ρ - 1 ∧
      ∃ zbs : Fin P.chart.r ⊕ Fin D.numBoundary → P.sliceScaledNormalization jH, (∀ b, (zbs b : EH) = P.sliceScaledBoundary jH b) ∧
        (∀ δ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH) zbs, ∃ θ ∈ P.sliceTangentDerivations, ∀ z, ∀ hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ∀ h : z ∈ P.chart.R,
          ((δ ⟨jH ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH (θ z)) ∧
        ∀ θ ∈ P.sliceTangentDerivations, ∃ δ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH) zbs, ∀ z, ∀ hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ∀ h : z ∈ P.chart.R,
          ((δ ⟨jH ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH (θ z)) ∧
    ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
      IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
      let Φ := completionFlow Vh uth

      ((∀ Y ∈ P.completedSliceTangentDerivations cmp, Y ∈ Submodule.span (ChartCompletion P.chart) (P.flowInvariantDerivations cmp Vh)) ∧
        (∀ θ ∈ P.sliceTangentDerivations, ∃! Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), Y ∈ P.flowInvariantDerivations cmp Vh ∧
          ∀ (z : P.chart.R) (h : θ z ∈ P.chart.R), Y (Φ (cmp z)) = Φ (cmp ⟨θ z, h⟩)) ∧
        (∀ Y ∈ P.flowInvariantDerivations cmp Vh, ∃ (m : ℕ) (a : Fin m → ChartCompletion P.chart) (θs : Fin m → Derivation k E E),
          (∀ i, Vh (a i) = 0 ∧ θs i ∈ P.sliceTangentDerivations) ∧
          ∀ (z : P.chart.R) (h : ∀ i, θs i z ∈ P.chart.R), Y (Φ (cmp z)) = ∑ i, a i * Φ (cmp ⟨θs i z, h i⟩)) ∧
        (∀ Y ∈ P.flowInvariantDerivations cmp Vh, (∀ z : P.chart.R, Y (Φ (cmp z)) = 0) → Y = 0) ∧
        ∀ θ ∈ P.chartFoliationLogDerivations, ∀ θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart cmp θ θh →
          ∃ Y ∈ Submodule.span (ChartCompletion P.chart) (P.flowInvariantDerivations cmp Vh), θh = θh uth • Vh + Y) ∧

      ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
        (∃ QR : Ideal (P.sliceRing jH), QR.IsPrime ∧
          (∀ w : P.sliceRing jH, w ∈ QR ↔ ∃ z : P.chart.R, jH z = w ∧ epsh (Φ (cmp z)) = 0) ∧
          ∃ sb : Fin D.numBoundary → localizationAt (P.sliceRing jH) QR, (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
            IsFreeStronglyGoodAt (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceRing jH) QR) sb) ∧
        ∃ Q : Ideal (P.sliceScaledNormalization jH), Q.IsPrime ∧
          (∀ w : P.sliceScaledNormalization jH, w ∈ Q ↔ ∃ z : P.chart.R, jH z = w ∧ epsh (Φ (cmp z)) = 0) ∧
          (∀ i, IsUnitIn (localizationAt (P.sliceScaledNormalization jH) Q) (P.sliceScaledBoundary jH (.inl i))) ∧
          ∃ sb : Fin D.numBoundary → localizationAt (P.sliceScaledNormalization jH) Q, (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
            IsFreeStronglyGoodAt (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceScaledNormalization jH) Q) sb

theorem sliceRemainingConjuncts_of_afterHenselQuotient (h : SliceRemainingConjunctsAfterHenselQuotient k Ω) : SliceRemainingConjuncts k Ω := by
  intro n ρ E _ _ D P hP hGG
  refine ⟨exists_isSliceMap P hP, fun EH _ _ jH hj => ?_⟩
  exact ⟨⟨trdeg_sliceField_eq P jH hP hj, isLocalIndEtaleOver_sliceScaledNormalization_RH P jH hP hj, isHenselizationAtOrigin_RH P jH hP hj⟩, exists_eq_sum_smul_foliationLogDerivations_of_mem_chartFoliationLogDerivations P hP,
    h n ρ E D P hP hGG EH jH hj⟩

theorem sliceLemma_of_sliceRemainingConjunctsAfterHenselQuotient (h : SliceRemainingConjunctsAfterHenselQuotient k Ω) : SliceProperties k Ω := sliceLemma_of_sliceRemainingConjuncts k Ω (sliceRemainingConjuncts_of_afterHenselQuotient k Ω h)

end Foliation.AllRanks.Local.Slicing
