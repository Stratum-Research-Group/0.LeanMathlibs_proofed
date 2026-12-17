import Foliation.AllRanks.Local.Slicing.SliceTheorem

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceRemainingConjuncts : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  (∃ (EH : Type u) (_ : Field EH) (_ : Algebra k EH) (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH) ∧
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →

    (Algebra.trdeg k (P.sliceField jH) = ((n - 1 : ℕ) : Cardinal) ∧
      IsLocalIndEtaleOver (P.sliceScaledNormalization jH) (P.sliceRing jH) ∧ IsHenselizationAtOrigin (P.sliceCoefficientField jH) (P.sliceRing jH) (P.sliceVariables jH)) ∧

    (∀ θ ∈ P.chartFoliationLogDerivations, ∃ (m : ℕ) (a : Fin m → E) (θs : Fin m → Derivation k E E),
        (∀ i, a i ∈ P.chart.R ∧ θs i ∈ P.foliationLogDerivations) ∧ θ = ∑ i, a i • θs i) ∧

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

theorem sliceLemma_of_sliceRemainingConjuncts (hRest : SliceRemainingConjuncts k Ω) : SliceProperties k Ω := by
  intro n ρ E _ _ D P hP hGG
  obtain ⟨hex, hR⟩ := hRest n ρ E D P hP hGG
  refine ⟨hex, fun EH _ _ jH hj => ?_⟩
  obtain ⟨⟨htr, hind, hhens⟩, hgen, ⟨hrk, hsat⟩, h36⟩ := hR EH jH hj
  refine ⟨⟨⟨isRegularLocalRing_sliceScaledNormalization P jH hP hj⟩, sliceScaledNormalization_eq_sum_sliceField_mul_laurentMonomial P jH hP hj,
      fun w => ⟨fun h => mem_sliceBaseRing_of_mem_sliceScaledNormalization_of_mem_sliceField P jH hP hj h.1 h.2, fun h => mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH h⟩,
      ⟨isLocalRing_sliceBaseRing P jH hP hj⟩, isIntegrallyClosed_sliceBaseRing P jH hP hj, fg_sliceField P jH hP hj, htr, laurentMonomial_zb_ne_zero P jH hP hj,
      eq_zero_of_sum_mul_laurentMonomial_zb_eq_zero P jH hP hj, sliceScaledNormalization_le_adjoin_zb P jH hP hj, fg_sliceAffineRing P jH hP, isIntegrallyClosed_sliceAffineRing P jH hP, exists_prime_sliceBaseRing_eq_localizationAt_sliceAffineRing P jH hP hj,
      hind, hhens⟩,
    ⟨exists_homogeneous_decomposition_foliationLogDerivations P hP, foliationLogDerivations_subset_chartFoliationLogDerivations P hP, hgen, v_mem_foliationLogDerivations P hP, sub_apply_ut_smul_V_mem_sliceTangentDerivations P hP, exists_homogeneous_decomposition_sliceTangentDerivations P hP, lie_mem_sliceTangentDerivations P hP,
      lie_V_mem_sliceTangentDerivations P hP⟩,
    ⟨laurentMonomial_inv_mul_restrictsToSlice_mem_sliceField P jH hP hj, lie_mem_sliceFoliation P jH hP hj, hrk, hsat⟩, h36⟩

end Foliation.AllRanks.Local.Slicing
