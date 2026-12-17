import Foliation.AllRanks.Local.Slicing.DescentExtensionExists
import Foliation.CodimOne.PowerSeries.LogDerivationFrameBasis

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

omit [CharZero k] in

theorem lie_mem_logFoliationOn_of_involutive [CharZero k] {O : Subalgebra k EH} {ι : Type*} (x : ι → O)
    (hF : ∀ X ∈ P.sliceFoliation jH, ∀ Y ∈ P.sliceFoliation jH, ⁅X, Y⁆ ∈ P.sliceFoliation jH) {X Y : Derivation k O O}
    (hX : X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) O x) (hY : Y ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) O x) :
    ⁅X, Y⁆ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) O x := by
  obtain ⟨hXl, θ₁, hθ₁, h₁⟩ := Submodule.mem_inf.1 hX
  obtain ⟨hYl, θ₂, hθ₂, h₂⟩ := Submodule.mem_inf.1 hY
  refine Submodule.mem_inf.2 ⟨CodimOne.PowerSeries.logDerivationsLieClosed k O ι x X Y hXl hYl, ⁅θ₁, θ₂⁆,
    lie_mem_extendedFoliation hF hθ₁ hθ₂, fun s => ?_⟩
  rw [Derivation.commutator_apply, Derivation.commutator_apply, h₂ s, h₁ s, h₁ (Y s), h₂ (X s)]
  rfl

include hP hc hVh hu hj in

theorem mem_MB_ext_of_scaledBoundaryNormalization {W₁ W₂ : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (h₁ : W₁ ∈ localizedCommutingLogDerivations P cmp Vh epsh)
    (h₂ : W₂ ∈ localizedCommutingLogDerivations P cmp Vh epsh)
    (h : ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → W₁ (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z))) =
      W₂ (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)))) : W₁ = W₂ :=
  sub_eq_zero.1 (mem_MB_eq_zero_of_vanish_scaledBoundaryNormalization P hP hc hVh hu epsh (Submodule.sub_mem _ h₁ h₂) fun z hz => by
    rw [Derivation.sub_apply, h z hz, sub_self])

include hj in

theorem exists_restriction_mem_logFoliationOn {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) :
    ∃ X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj),
      ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → ∀ h : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh,
        (X ⟨jH z, h⟩ : EH) = P.sliceMapExtendByZero jH (θ z) := by
  obtain ⟨δ, hδ⟩ := exists_derivation_extend_sliceRestrictDerivation P jH hP hj hθ
  have hR := restrictsToSlice_of_extend_sliceRestrictDerivation P jH hP hj hθ hδ
  have hQ := isPrime_Qsh P jH hP hc hVh hu epsh hj
  have hle := sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj
  have hδO : ∀ w ∈ P.sliceScaledNormalization jH, δ w ∈ P.sliceScaledNormalization jH := fun w hw => by
    have := hδ ⟨w, hw⟩
    simp only at this
    rw [this]; exact (sliceRestrictDerivation P jH hP hj hθ ⟨w, hw⟩).2
  have hδQ : ∀ f ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh, δ f ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff _ _ hQ _).1 hf
    have hb0 : (b : EH) ≠ 0 := fun h0 => hb (by
      have : b = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _)
    have hinv : (b : EH)⁻¹ ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
      (mem_localizationAt_iff _ _ hQ _).2 ⟨1, b, hb, by rw [OneMemClass.coe_one, one_div]⟩
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    exact mul_mem (pow_mem hinv 2)
      (sub_mem (mul_mem (hle b.2) (hle (hδO _ a.2))) (mul_mem (hle a.2) (hle (hδO _ b.2))))
  let X : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh) := Derivation.mk'
    { toFun := fun f => ⟨δ f, hδQ f f.2⟩
      map_add' := fun f g => Subtype.ext (by simp)
      map_smul' := fun c f => Subtype.ext (by simp) }
    (fun f g => Subtype.ext (by simp [Derivation.leibniz]))
  have hXapp : ∀ f, ((X f : sharpSliceLocalRing P jH hP hc hVh hu epsh) : EH) = δ f := fun f => rfl
  have hval : ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → δ (jH z) = P.sliceMapExtendByZero jH (θ z) := fun z hz => by
    rw [← sliceMapExtendByZero_coe]; exact hR _ hz z.2 (scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ hz))
  refine ⟨X, Submodule.mem_inf.2 ⟨fun i => ?_, δ, restrictsToSlice_mem_extendedFoliation P jH hP hj hθ hR, fun f => rfl⟩,
    fun z hz h => by rw [hXapp]; exact hval z hz⟩
  obtain ⟨w, hw, hwe⟩ := hθ.1.2.2 (.inr i)
  have hzR := zs_mem_R P hP (.inr i)
  have hwR := scaledBoundaryNormalization_le_R P hP hw
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨P.sliceMapExtendByZero jH w, hle (sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization P jH hP hw)⟩, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul]
  rw [hXapp]
  show P.sliceMapExtendByZero jH w * P.sliceScaledBoundary jH (.inr i) = δ (P.sliceMapExtendByZero jH (scaledBoundary P.chart P.boundaryScale (.inr i)))
  rw [sliceMapExtendByZero_apply_of_mem_R P jH hzR, hval _ (zs_mem_scaledBoundaryNormalization P hP _), hwe, sliceMapExtendByZero_mul P jH hzR hwR, mul_comm]
  show P.sliceMapExtendByZero jH (scaledBoundary P.chart P.boundaryScale (.inr i)) * P.sliceMapExtendByZero jH w = _
  rw [sliceMapExtendByZero_apply_of_mem_R P jH hzR]

noncomputable def extendSliceToCompletion (hGG : IsFreeStronglyGoodAtCentreLocalization P.chart) (heps : P.IsContinuousPointExtension cmp epsh)
    (X : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh)) :
    Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh) := by
  classical
  exact if h : X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj) then
    Classical.choose (exists_extension_mem_MB_of_mem_logFoliationOn P jH hP hc hVh hu epsh hj hGG heps h) else 0

theorem extendSliceToCompletion_spec (hGG : IsFreeStronglyGoodAtCentreLocalization P.chart) (heps : P.IsContinuousPointExtension cmp epsh)
    {X : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh)}
    (hX : X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj)) :
    extendSliceToCompletion P jH hP hc hVh hu epsh hj hGG heps X ∈ localizedCommutingLogDerivations P cmp Vh epsh ∧
      ∀ f, extendSliceToCompletion P jH hP hc hVh hu epsh hj hGG heps X (sharpSliceLocalMap P jH hP hc hVh hu epsh hj f) =
        sharpSliceLocalMap P jH hP hc hVh hu epsh hj (X f) := by
  classical
  unfold extendSliceToCompletion
  rw [dif_pos hX]
  exact Classical.choose_spec (exists_extension_mem_MB_of_mem_logFoliationOn P jH hP hc hVh hu epsh hj hGG heps hX)

include hj in

theorem mem_MB_ext_of_iota {W₁ W₂ : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (h₁ : W₁ ∈ localizedCommutingLogDerivations P cmp Vh epsh)
    (h₂ : W₂ ∈ localizedCommutingLogDerivations P cmp Vh epsh)
    (h : ∀ f, W₁ (sharpSliceLocalMap P jH hP hc hVh hu epsh hj f) = W₂ (sharpSliceLocalMap P jH hP hc hVh hu epsh hj f)) : W₁ = W₂ := by
  apply mem_MB_ext_of_scaledBoundaryNormalization P jH hP hc hVh hu epsh hj h₁ h₂
  intro z hz
  have hm : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
    sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj ((mem_sliceScaledNormalization_iff P jH).2 ⟨z, hz, rfl⟩)
  rw [← sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj z hz hm]
  exact h _

end Foliation.AllRanks.Local.Slicing
