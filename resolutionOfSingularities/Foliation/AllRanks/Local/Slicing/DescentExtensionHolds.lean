import Foliation.AllRanks.Local.Slicing.DescentExtensionProperties
import Foliation.AllRanks.Local.Slicing.TransversalSplitting

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
  {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart}
  (hc : IsCompletionMap P.chart cmp) {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh)
  {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω) (hj : P.IsSliceMap jH)

theorem extendedDerivations_extendSliceToCompletion_eq_MB (hGG : IsFreeStronglyGoodAtCentreLocalization P.chart) (heps : P.IsContinuousPointExtension cmp epsh) :
    letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
    GoodLocus.extendedDerivations (logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj))
      (extendSliceToCompletion P jH hP hc hVh hu epsh hj hGG heps) = localizedCommutingLogDerivations P cmp Vh epsh := by
  classical
  letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨X, hX, rfl⟩
    exact (extendSliceToCompletion_spec P jH hP hc hVh hu epsh hj hGG heps hX).1
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Y, hY, rfl⟩
    have h3 := completionFlatDerivationsDescription n ρ E D P hP hGG cmp hc Vh hVh uth hu
    obtain ⟨m, a, θs, hprop, hrep⟩ := h3.2.2.1 Y hY
    have hex : ∀ i, ∃ X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj),
        ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → ∀ h : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh,
          (X ⟨jH z, h⟩ : EH) = P.sliceMapExtendByZero jH (θs i z) := fun i =>
      exists_restriction_mem_logFoliationOn P jH hP hc hVh hu epsh hj (hprop i).2
    choose X hX hXv using hex
    have hsum : localizedDerivation (RingHom.ker epsh) Y =
        ∑ i, algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) (a i) • extendSliceToCompletion P jH hP hc hVh hu epsh hj hGG heps (X i) := by
      apply mem_MB_ext_of_scaledBoundaryNormalization P jH hP hc hVh hu epsh hj (Submodule.subset_span ⟨Y, hY, rfl⟩)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (extendSliceToCompletion_spec P jH hP hc hVh hu epsh hj hGG heps (hX i)).1)
      intro z hz
      have hm : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
        sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj ((mem_sliceScaledNormalization_iff P jH).2 ⟨z, hz, rfl⟩)
      have hθR : ∀ i, θs i z ∈ P.chart.R := fun i => scaledBoundaryNormalization_le_R P hP ((hprop i).2.1.2.1 _ hz)
      have hθO : ∀ i, θs i z ∈ scaledBoundaryNormalization P.chart P.boundaryScale := fun i => (hprop i).2.1.2.1 _ hz
      rw [show toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)) =
        algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) (completionFlow Vh uth (cmp z)) from rfl, localizedDerivation_algebraMap, hrep z hθR]
      rw [derivation_finset_sum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [show algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) (completionFlow Vh uth (cmp z)) =
        sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨jH z, hm⟩ from (sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj z hz hm).symm]
      rw [(extendSliceToCompletion_spec P jH hP hc hVh hu epsh hj hGG heps (hX i)).2]
      have hm2 : jH ⟨θs i z, hθR i⟩ ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
        sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj ((mem_sliceScaledNormalization_iff P jH).2 ⟨⟨θs i z, hθR i⟩, hθO i, rfl⟩)
      have e : X i ⟨jH z, hm⟩ = ⟨jH ⟨θs i z, hθR i⟩, hm2⟩ := by
        apply Subtype.ext
        rw [hXv i z hz hm, sliceMapExtendByZero_apply_of_mem_R P jH (hθR i)]
      rw [e, sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj ⟨θs i z, hθR i⟩ (hθO i) hm2]
      rfl
    rw [SetLike.mem_coe, hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨X i, hX i, rfl⟩)

variable (k Ω) in

theorem sliceTangentExtends : SliceTangentExtends k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hc Vh hVh uth hu epsh heps
  haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
  have hspec := fun {X} (hX : X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh)
    (boundaryOfLocalization P jH hP hc hVh hu epsh hj)) => extendSliceToCompletion_spec P jH hP hc hVh hu epsh hj hGG heps hX
  have hinv : ∀ X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj),
      ∀ Y ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj),
        ⁅X, Y⁆ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj) :=
    fun X hX Y hY => lie_mem_logFoliationOn_of_involutive P jH _ (lie_mem_sliceFoliation P jH hP hj) hX hY
  have huniq := fun {W₁ W₂ : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (h₁ : W₁ ∈ localizedCommutingLogDerivations P cmp Vh epsh)
    (h₂ : W₂ ∈ localizedCommutingLogDerivations P cmp Vh epsh) (h : ∀ f, W₁ (sharpSliceLocalMap P jH hP hc hVh hu epsh hj f) =
      W₂ (sharpSliceLocalMap P jH hP hc hVh hu epsh hj f)) => mem_MB_ext_of_iota P jH hP hc hVh hu epsh hj h₁ h₂ h
  refine ⟨boundaryOfLocalization P jH hP hc hVh hu epsh hj, fun i => rfl, extendSliceToCompletion P jH hP hc hVh hu epsh hj hGG heps, ⟨?_, ?_, ?_, ?_⟩,
    extendedDerivations_extendSliceToCompletion_eq_MB P jH hP hc hVh hu epsh hj hGG heps, fun X hX => (hspec hX).1, hinv⟩
  · intro X hX Y hY
    have hXY := Submodule.add_mem _ hX hY
    apply huniq (hspec hXY).1 (Submodule.add_mem _ (hspec hX).1 (hspec hY).1)
    intro f
    rw [(hspec hXY).2, Derivation.add_apply, Derivation.add_apply, (hspec hX).2, (hspec hY).2, map_add]
  · intro a X hX
    have haX := Submodule.smul_mem _ a hX
    apply huniq (hspec haX).1 (Submodule.smul_mem _ _ (hspec hX).1)
    intro f
    rw [(hspec haX).2, Derivation.smul_apply, Derivation.smul_apply, (hspec hX).2, smul_eq_mul, smul_eq_mul,
      map_mul]
    rfl
  · intro X hX f
    exact (hspec hX).2 f
  · intro X hX Y hY
    have hXY := hinv X hX Y hY
    apply huniq (hspec hXY).1 (isInvolutive_localizedCommutingLogDerivations P hP hc hVh hu epsh _ (hspec hX).1 _ (hspec hY).1)
    intro f
    rw [(hspec hXY).2, Derivation.commutator_apply, Derivation.commutator_apply, (hspec hX).2, (hspec hY).2,
      (hspec hX).2, (hspec hY).2, map_sub]

end Foliation.AllRanks.Local.Slicing
