import Foliation.AllRanks.Local.Slicing.TangentMultipleRestriction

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

include hj in
theorem isUnit_iota_of_not_mem_twistedPrimeSharp (b : P.sliceScaledNormalization jH) (hb : b ∉ twistedPrimeSharp P jH hP hc hVh hu epsh) :
    IsUnit (sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨b, sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj b.2⟩) := by
  rw [sharpSliceLocalMap_of P jH hP hc hVh hu epsh hj b]
  exact isUnit_sharpSliceMap P jH hP hc hVh hu epsh hj b hb

include hj in

theorem comp_iota_eq_of_eq_on_sliceScaledNormalization (W : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh))
    (X : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh))
    (h : ∀ a : P.sliceScaledNormalization jH, W (sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨a, sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj a.2⟩) =
      sharpSliceLocalMap P jH hP hc hVh hu epsh hj (X ⟨a, sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj a.2⟩))
    (f : sharpSliceLocalRing P jH hP hc hVh hu epsh) :
    W (sharpSliceLocalMap P jH hP hc hVh hu epsh hj f) = sharpSliceLocalMap P jH hP hc hVh hu epsh hj (X f) := by
  have hQ := isPrime_Qsh P jH hP hc hVh hu epsh hj
  have hle := sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj
  set ι := sharpSliceLocalMap P jH hP hc hVh hu epsh hj with hιdef
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff _ _ hQ _).1 f.2
  have hb0 : (b : EH) ≠ 0 := fun h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this]; exact Ideal.zero_mem _)
  have hfb : f * ⟨b, hle b.2⟩ = ⟨a, hle a.2⟩ := Subtype.ext (by
    simp only [Subalgebra.coe_mul]; rw [hab]; field_simp)
  have h1 := congrArg (fun g => W (ι g)) hfb
  have h2 := congrArg (fun g => ι (X g)) hfb
  simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul] at h1 h2
  rw [h a] at h1
  rw [h b] at h1
  have hu' := isUnit_iota_of_not_mem_twistedPrimeSharp P jH hP hc hVh hu epsh hj b hb
  have e : ι ⟨b, hle b.2⟩ * (W (ι f) - ι (X f)) = 0 := by
    have : ι f * ι (X ⟨b, hle b.2⟩) + ι ⟨b, hle b.2⟩ * W (ι f) =
        ι f * ι (X ⟨b, hle b.2⟩) + ι ⟨b, hle b.2⟩ * ι (X f) := h1.trans h2.symm
    rw [mul_sub]
    exact sub_eq_zero.2 (add_left_cancel this)
  exact sub_eq_zero.1 ((hu'.mul_right_eq_zero).1 e)

include hj in

theorem exists_extension_mem_MB_of_mem_logFoliationOn (hGG : IsFreeStronglyGoodAtCentreLocalization P.chart) (heps : P.IsContinuousPointExtension cmp epsh)
    {X : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh)}
    (hX : X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj)) :
    ∃ W ∈ localizedCommutingLogDerivations P cmp Vh epsh, ∀ f, W (sharpSliceLocalMap P jH hP hc hVh hu epsh hj f) = sharpSliceLocalMap P jH hP hc hVh hu epsh hj (X f) := by
  obtain ⟨s0, hs0O, hs0ε, θ, hθ, hθe⟩ := exists_mul_eq_restrict_of_mem_logFoliationOn P jH hP hc hVh hu epsh hj hGG heps hX
  have h3 := completionFlatDerivationsDescription n ρ E D P hP hGG cmp hc Vh hVh uth hu
  obtain ⟨Y, ⟨hY, hYe⟩, -⟩ := h3.2.1 θ hθ
  have hle := sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj
  have hunit := isUnit_toPowerSeriesLocalization_of_ne_zero P epsh hs0ε
  set ι := sharpSliceLocalMap P jH hP hc hVh hu epsh hj with hιdef
  refine ⟨((hunit.unit⁻¹ : (localizedCompletion P.chart epsh)ˣ) : localizedCompletion P.chart epsh) • localizedDerivation (RingHom.ker epsh) Y,
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y, hY, rfl⟩), ?_⟩
  apply comp_iota_eq_of_eq_on_sliceScaledNormalization P jH hP hc hVh hu epsh hj
  intro a
  obtain ⟨z, hz, hza⟩ := (mem_sliceScaledNormalization_iff P jH).1 a.2
  have hθO : θ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hθ.1.2.1 _ hz
  have hθR : θ z ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP hθO
  have hfa : (⟨a, hle a.2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) = ⟨jH z, by rw [hza]; exact hle a.2⟩ :=
    Subtype.ext hza.symm
  rw [hfa, sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj z hz]
  rw [Derivation.smul_apply, smul_eq_mul, show toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)) =
    algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) (completionFlow Vh uth (cmp z)) from rfl, localizedDerivation_algebraMap]
  have hYz := hYe z hθR
  have e1 : toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp ⟨θ z, hθR⟩)) =
      ι ⟨jH ⟨θ z, hθR⟩, hle ((mem_sliceScaledNormalization_iff P jH).2 ⟨⟨θ z, hθR⟩, hθO, rfl⟩)⟩ :=
    (sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj ⟨θ z, hθR⟩ hθO _).symm
  have hs0R : jH s0 ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh := hle ((mem_sliceScaledNormalization_iff P jH).2 ⟨s0, hs0O, rfl⟩)
  have e2 : (⟨jH s0, hs0R⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) * X ⟨jH z, by rw [hza]; exact hle a.2⟩ =
      ⟨jH ⟨θ z, hθR⟩, hle ((mem_sliceScaledNormalization_iff P jH).2 ⟨⟨θ z, hθR⟩, hθO, rfl⟩)⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    rw [hθe z hz, sliceMapExtendByZero_apply_of_mem_R P jH hθR]
  have e3 : ι ⟨jH s0, hs0R⟩ = toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp s0)) :=
    sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj s0 hs0O hs0R
  show _ * algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) (Y (completionFlow Vh uth (cmp z))) = _
  rw [hYz]
  show _ * toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp ⟨θ z, hθR⟩)) = _
  rw [e1, ← e2, map_mul, e3, ← mul_assoc]
  have : ((hunit.unit⁻¹ : (localizedCompletion P.chart epsh)ˣ) : localizedCompletion P.chart epsh) * toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp s0)) = 1 :=
    hunit.val_inv_mul
  rw [this, one_mul]

end Foliation.AllRanks.Local.Slicing
