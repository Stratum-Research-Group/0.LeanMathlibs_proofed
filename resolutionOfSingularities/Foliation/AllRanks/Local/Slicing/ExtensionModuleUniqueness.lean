import Foliation.AllRanks.Local.Slicing.DescentModuleStatements
import Foliation.AllRanks.Local.Slicing.SliceFoliationRank

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart}
  (hc : IsCompletionMap P.chart cmp) {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh)
  {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth)

include hP hc hVh hu in

theorem derivation_eq_zero_of_vanish_completionFlow_cmp {W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hWu : W uth = 0)
    (h0 : ∀ z : P.chart.R, W (completionFlow Vh uth (cmp z)) = 0) : W = 0 := by
  obtain ⟨-, -, hVΦ, -, -, -, hdense, htay, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  have hum := completion_image_ut_mem_varsIdeal P hP hc hu
  have hker0 : ∀ g, Vh g = 0 → W g = 0 := by
    intro g hg
    apply CodimOne.Local.eq_of_forall_sub_mem_varsIdeal_pow
    intro N
    rw [sub_zero]
    obtain ⟨z, hz⟩ := hdense g hg (N + 1)
    have h := CodimOne.PowerSeries.derivationMapsPowSuccToPow k _ W _ N _ hz
    rw [map_sub, h0 z, zero_sub] at h
    have h2 := neg_mem h
    rwa [neg_neg] at h2
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply CodimOne.Local.eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  rw [sub_zero]
  have ht := htay f N
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ht
  obtain ⟨w, hw⟩ := ht
  have hT : W (∑ j ∈ Finset.range N, MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ *
      completionFlow Vh uth ((⇑Vh)^[j] f) * uth ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_assoc, CodimOne.Local.derivation_C_inv_factorial_mul W, Derivation.leibniz, Derivation.leibniz_pow, hWu,
      hker0 _ (hVΦ _)]
    simp
  have e : W f = W (w * uth ^ N) := by
    rw [hw, map_sub, hT, sub_zero]
  rw [e, Derivation.leibniz, Derivation.leibniz_pow, hWu]
  simp only [smul_zero, mul_zero, smul_eq_mul, zero_add]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hum N)

include hP hc hVh hu in

theorem vanish_completionFlow_cmp_of_vanish_scaledBoundaryNormalization {W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)}
    (h : ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → W (completionFlow Vh uth (cmp z)) = 0) :
    ∀ z : P.chart.R, W (completionFlow Vh uth (cmp z)) = 0 := by
  obtain ⟨hle, hie⟩ := hP.2.2.2.1.2.2.1
  let S := scaledBoundaryNormalization P.chart P.boundaryScale
  let T := P.chart.R
  let φ : T →+* ChartCompletion P.chart := completionSliceRetraction P hP hc hVh hu
  letI : Algebra S T := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI : Algebra T (ChartCompletion P.chart) := φ.toAlgebra
  letI : Algebra S (ChartCompletion P.chart) := (φ.comp (Subalgebra.inclusion hle).toRingHom).toAlgebra
  haveI : IsScalarTower S T (ChartCompletion P.chart) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hφ : ∀ t : T, φ t = completionFlow Vh uth (cmp t) := fun t => completionSliceRetraction_apply P hP hc hVh hu t
  let Dq : Derivation S T (ChartCompletion P.chart) :=
    { toFun := fun t => W (φ t)
      map_add' := fun a b => by
        show W (φ (a + b)) = W (φ a) + W (φ b)
        rw [map_add, map_add]
      map_smul' := fun s t => by
        show W (φ (s • t)) = (algebraMap S (ChartCompletion P.chart) s) * W (φ t)
        have e1 : φ (s • t) = φ (Subalgebra.inclusion hle s) * φ t := by
          rw [← map_mul]; rfl
        rw [e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have h0 : W (φ (Subalgebra.inclusion hle s)) = 0 := by
          rw [hφ]; exact h _ s.2
        rw [h0, mul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        show W (φ 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun a b => by
        show W (φ (a * b)) = a • W (φ b) + b • W (φ a)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        rfl }
  have hD := GoodLocus.derivation_eq_zero_of_localIndEtale hie Dq
  intro z
  have : Dq z = 0 := by rw [hD]; rfl
  rw [← hφ]; exact this

omit [CharZero k] in
theorem toPowerSeriesLocalization_injective (epsh : ChartCompletion P.chart →+* Ω) : Function.Injective (toPowerSeriesLocalization (k := k) (RingHom.ker epsh)) := by
  intro a b hab
  have := congrArg Subtype.val hab
  exact IsFractionRing.injective (ChartCompletion P.chart) (PowerSeriesFractionField (ChartVars P.chart) P.chart.κ) this

include hP hu in

theorem exists_mul_eq_localizedDerivation_of_mem_MB (epsh : ChartCompletion P.chart →+* Ω) {W : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (hW : W ∈ localizedCommutingLogDerivations P cmp Vh epsh) :
    ∃ s : ChartCompletion P.chart, epsh s ≠ 0 ∧ ∃ W' : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), W' uth = 0 ∧
      localizedDerivation (RingHom.ker epsh) W' = toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s • W := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    exact ⟨1, by rw [map_one]; exact one_ne_zero, Y, completedSliceTangentDerivations_apply_ut_image_eq_zero P hP hu hY.1, by rw [map_one, one_smul]⟩
  | zero =>
    exact ⟨1, by rw [map_one]; exact one_ne_zero, 0, rfl, by rw [localizedDerivation_zero, smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s₁, hs₁, W₁, hW₁u, hW₁⟩ := hx
    obtain ⟨s₂, hs₂, W₂, hW₂u, hW₂⟩ := hy
    refine ⟨s₁ * s₂, by rw [map_mul]; exact mul_ne_zero hs₁ hs₂, s₂ • W₁ + s₁ • W₂, ?_, ?_⟩
    · rw [Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, hW₁u, hW₂u, smul_zero, smul_zero,
        add_zero]
    · rw [localizedDerivation_add]
      refine Derivation.ext fun z => ?_
      rw [Derivation.add_apply, localizedDerivation_smul, localizedDerivation_smul, hW₁, hW₂]
      simp only [Derivation.smul_apply, smul_eq_mul, Derivation.add_apply, map_mul]
      show toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s₂ * (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s₁ * x z) +
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s₁ * (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s₂ * y z) =
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s₁ * toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s₂ * (x z + y z)
      ring
  | smul c x _ hx =>
    obtain ⟨s, hs, W', hW'u, hW'⟩ := hx
    haveI := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective (RingHom.ker epsh).primeCompl c
    have hct : c * toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (t : ChartCompletion P.chart) = toPowerSeriesLocalization (k := k) (RingHom.ker epsh) a := by
      rw [← hat]; exact IsLocalization.mk'_spec _ a t
    have ht : epsh (t : ChartCompletion P.chart) ≠ 0 := t.2
    refine ⟨t * s, by rw [map_mul]; exact mul_ne_zero ht hs, a • W', ?_, ?_⟩
    · rw [Derivation.smul_apply, hW'u, smul_zero]
    · refine Derivation.ext fun z => ?_
      rw [localizedDerivation_smul, hW']
      simp only [Derivation.smul_apply, smul_eq_mul, map_mul]
      show toPowerSeriesLocalization (k := k) (RingHom.ker epsh) a * (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s * x z) =
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) t * toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s * (c * x z)
      rw [← hct]; ring

include hP hc hVh hu in

theorem mem_MB_eq_zero_of_vanish_scaledBoundaryNormalization (epsh : ChartCompletion P.chart →+* Ω) {W : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (hW : W ∈ localizedCommutingLogDerivations P cmp Vh epsh)
    (h0 : ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → W (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z))) = 0) :
    W = 0 := by
  obtain ⟨s, hs, W', hW'u, hW'⟩ := exists_mul_eq_localizedDerivation_of_mem_MB P hP hu epsh hW
  have hk : ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → W' (completionFlow Vh uth (cmp z)) = 0 := by
    intro z hz
    apply toPowerSeriesLocalization_injective P epsh
    have := congrArg (fun D' : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh) =>
      D' (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)))) hW'
    simp only [Derivation.smul_apply, smul_eq_mul, h0 z hz, mul_zero] at this
    rw [map_zero, ← this]
    exact (localizedDerivation_algebraMap _ W' _).symm
  have hW0 : W' = 0 := derivation_eq_zero_of_vanish_completionFlow_cmp P hP hc hVh hu hW'u (vanish_completionFlow_cmp_of_vanish_scaledBoundaryNormalization P hP hc hVh hu hk)
  rw [hW0, localizedDerivation_zero] at hW'
  have hunit := isUnit_toPowerSeriesLocalization_of_ne_zero P epsh hs
  refine Derivation.ext fun z => ?_
  have := congrArg (fun D' : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh) => D' z) hW'
  simp only [Derivation.zero_apply, Derivation.smul_apply, smul_eq_mul] at this
  rw [Derivation.zero_apply]
  exact (hunit.mul_right_eq_zero).mp this.symm

end Foliation.AllRanks.Local.Slicing
