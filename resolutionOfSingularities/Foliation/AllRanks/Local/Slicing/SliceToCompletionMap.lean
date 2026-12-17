import Foliation.AllRanks.Local.Slicing.CompletionTransferStatements
import Foliation.AllRanks.Local.Slicing.ChartCompletionFlat
import Foliation.AllRanks.Local.Slicing.SliceRegularity
import Foliation.AllRanks.Local.Slicing.LocalizeIndEtale

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
  {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω) (hj : P.IsSliceMap jH)

noncomputable def completionSliceRetraction : P.chart.R →+* ChartCompletion P.chart := (phiLRingHom P hP hc hVh hu).comp cmp

theorem completionSliceRetraction_apply (z : P.chart.R) : completionSliceRetraction P hP hc hVh hu z = completionFlow Vh uth (cmp z) := rfl

include hj in
theorem ker_toSliceRing_le_ker_completionSliceRetraction : RingHom.ker (toSliceRing P jH) ≤ RingHom.ker (completionSliceRetraction P hP hc hVh hu) := by
  intro z hz
  have hz0 : jH z = 0 := congrArg Subtype.val (hz : toSliceRing P jH z = 0)
  obtain ⟨w, hw, hzw⟩ := (hj.2.1 z).mp hz0
  exact ((completionFlow_respects_ring_structure P hP hc hVh hu).2.2.2.1 z).mpr ⟨w, hw, hzw⟩

noncomputable def sliceRingToCompletion : P.sliceRing jH →+* ChartCompletion P.chart :=
  (toSliceRing P jH).liftOfRightInverse (Function.surjInv (toSliceRing_surjective P jH)) (Function.rightInverse_surjInv _)
    ⟨completionSliceRetraction P hP hc hVh hu, ker_toSliceRing_le_ker_completionSliceRetraction P jH hP hc hVh hu hj⟩

theorem sliceRingToCompletion_toSliceRing (z : P.chart.R) : sliceRingToCompletion P jH hP hc hVh hu hj (toSliceRing P jH z) = completionFlow Vh uth (cmp z) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ z

theorem sliceRingToCompletion_mk (z : P.chart.R) (h : jH z ∈ P.sliceRing jH) : sliceRingToCompletion P jH hP hc hVh hu hj ⟨jH z, h⟩ = completionFlow Vh uth (cmp z) :=
  sliceRingToCompletion_toSliceRing P jH hP hc hVh hu hj z

noncomputable def sharpSliceMap : P.sliceScaledNormalization jH →+* localizedCompletion P.chart epsh :=
  (toPowerSeriesLocalization (RingHom.ker epsh)).comp ((sliceRingToCompletion P jH hP hc hVh hu hj).comp (Subalgebra.inclusion (sliceScaledNormalization_le_RH P jH)).toRingHom)

theorem sharpSliceMap_apply (a : P.sliceScaledNormalization jH) (z : P.chart.R) (hz : jH z = a) :
    sharpSliceMap P jH hP hc hVh hu epsh hj a = toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)) := by
  have e : (Subalgebra.inclusion (sliceScaledNormalization_le_RH P jH)).toRingHom a = toSliceRing P jH z := Subtype.ext hz.symm
  simp only [sharpSliceMap, RingHom.comp_apply, e, sliceRingToCompletion_toSliceRing]

theorem isUnit_toPowerSeriesLocalization_of_ne_zero {f : ChartCompletion P.chart} (hf : epsh f ≠ 0) : IsUnit (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) f) := by
  haveI := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  exact IsLocalization.map_units (localizedCompletion P.chart epsh) (⟨f, hf⟩ : (RingHom.ker epsh).primeCompl)

theorem not_isUnit_toPowerSeriesLocalization_of_eq_zero {f : ChartCompletion P.chart} (hf : epsh f = 0) : ¬ IsUnit (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) f) := by
  haveI := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  have := (IsLocalization.AtPrime.to_map_mem_maximal_iff (localizedCompletion P.chart epsh) (RingHom.ker epsh) f).2 hf
  exact (mem_maximalIdeal _).1 this

theorem isUnit_sharpSliceMap (b : P.sliceScaledNormalization jH) (hb : b ∉ twistedPrimeSharp P jH hP hc hVh hu epsh) : IsUnit (sharpSliceMap P jH hP hc hVh hu epsh hj b) := by
  obtain ⟨z, -, hz⟩ := (mem_sliceScaledNormalization_iff P jH).1 b.2
  rw [sharpSliceMap_apply P jH hP hc hVh hu epsh hj b z hz]
  refine isUnit_toPowerSeriesLocalization_of_ne_zero P epsh fun h0 => hb ?_
  exact (mem_twistedPrimeSharp P jH hP hc hVh hu epsh b).2 ⟨z, hz, h0⟩

theorem not_isUnit_sharpSliceMap (a : P.sliceScaledNormalization jH) (ha : a ∈ twistedPrimeSharp P jH hP hc hVh hu epsh) :
    ¬ IsUnit (sharpSliceMap P jH hP hc hVh hu epsh hj a) := by
  obtain ⟨z, hz, h0⟩ := (mem_twistedPrimeSharp P jH hP hc hVh hu epsh a).1 ha
  rw [sharpSliceMap_apply P jH hP hc hVh hu epsh hj a z hz]
  exact not_isUnit_toPowerSeriesLocalization_of_eq_zero P epsh h0

noncomputable abbrev sharpSliceLocalRing : Subalgebra k EH := localizationAt (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh)

include hj in
theorem isPrime_Qsh : (twistedPrimeSharp P jH hP hc hVh hu epsh).IsPrime := twistedPrimeSharp_isPrime P jH hP hc hVh hu epsh hj

include hj in

noncomputable abbrev sharpSliceLocalRingAlgebra : Algebra (P.sliceScaledNormalization jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) :=
  (Subalgebra.inclusion (le_localizationAt _ _ (isPrime_Qsh P jH hP hc hVh hu epsh hj))).toRingHom.toAlgebra

include hj in
theorem isLocalization_sharpSliceLocalRing : letI := sharpSliceLocalRingAlgebra P jH hP hc hVh hu epsh hj
    haveI := isPrime_Qsh P jH hP hc hVh hu epsh hj
    IsLocalization.AtPrime (sharpSliceLocalRing P jH hP hc hVh hu epsh) (twistedPrimeSharp P jH hP hc hVh hu epsh) :=
  isLocalization_localizationAt _ _ (isPrime_Qsh P jH hP hc hVh hu epsh hj)

include hj in

noncomputable def sharpSliceLocalMap : sharpSliceLocalRing P jH hP hc hVh hu epsh →+* localizedCompletion P.chart epsh :=
  letI := sharpSliceLocalRingAlgebra P jH hP hc hVh hu epsh hj
  haveI := isPrime_Qsh P jH hP hc hVh hu epsh hj
  haveI := isLocalization_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  IsLocalization.lift (M := (twistedPrimeSharp P jH hP hc hVh hu epsh).primeCompl) (g := sharpSliceMap P jH hP hc hVh hu epsh hj)
    (fun b => isUnit_sharpSliceMap P jH hP hc hVh hu epsh hj b b.2)

include hj in
theorem sharpSliceLocalMap_of (a : P.sliceScaledNormalization jH) :
    sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨a, le_localizationAt _ _ (isPrime_Qsh P jH hP hc hVh hu epsh hj) a.2⟩ =
      sharpSliceMap P jH hP hc hVh hu epsh hj a := by
  letI := sharpSliceLocalRingAlgebra P jH hP hc hVh hu epsh hj
  haveI := isPrime_Qsh P jH hP hc hVh hu epsh hj
  haveI := isLocalization_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  exact IsLocalization.lift_eq (M := (twistedPrimeSharp P jH hP hc hVh hu epsh).primeCompl) _ a

include hj in

theorem sharpSliceLocalMap_sliceMap (z : P.chart.R) (hz : (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (h : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh) :
    sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨jH z, h⟩ = toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)) := by
  have hm : jH z ∈ P.sliceScaledNormalization jH := (mem_sliceScaledNormalization_iff P jH).2 ⟨z, hz, rfl⟩
  have := sharpSliceLocalMap_of P jH hP hc hVh hu epsh hj ⟨jH z, hm⟩
  rw [sharpSliceMap_apply P jH hP hc hVh hu epsh hj ⟨jH z, hm⟩ z rfl] at this
  exact this

include hj in
theorem isLocalRing_sharpSliceLocalRing : IsLocalRing (sharpSliceLocalRing P jH hP hc hVh hu epsh) :=
  isLocalRing_localizationAt _ _ (isPrime_Qsh P jH hP hc hVh hu epsh hj)

include hj in

theorem sharpSliceLocalMap_isLocalHom : IsLocalHom (sharpSliceLocalMap P jH hP hc hVh hu epsh hj) := by
  haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  refine ⟨fun x hx => ?_⟩
  have hQ := isPrime_Qsh P jH hP hc hVh hu epsh hj
  obtain ⟨a, b, hb, hxe⟩ := (mem_localizationAt_iff _ _ hQ (x : EH)).1 x.2
  have hb0 : (b : EH) ≠ 0 := coe_ne_zero_of_not_mem_prime _ _ hQ hb
  have hao : ((a : P.sliceScaledNormalization jH) : EH) ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh := le_localizationAt _ _ hQ a.2
  have hbo : ((b : P.sliceScaledNormalization jH) : EH) ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh := le_localizationAt _ _ hQ b.2
  have hxb : x * ⟨b, hbo⟩ = ⟨a, hao⟩ := Subtype.ext (by
    show (x : EH) * (b : EH) = (a : EH)
    rw [hxe, div_mul_cancel₀ _ hb0])
  by_cases ha : a ∈ twistedPrimeSharp P jH hP hc hVh hu epsh
  · exfalso
    have h1 := congrArg (sharpSliceLocalMap P jH hP hc hVh hu epsh hj) hxb
    rw [map_mul, sharpSliceLocalMap_of, sharpSliceLocalMap_of] at h1
    exact not_isUnit_sharpSliceMap P jH hP hc hVh hu epsh hj a ha (h1 ▸ hx.mul (isUnit_sharpSliceMap P jH hP hc hVh hu epsh hj b hb))
  · have ha0 : (a : EH) ≠ 0 := coe_ne_zero_of_not_mem_prime _ _ hQ ha
    have hinv : (x : EH)⁻¹ ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
      (mem_localizationAt_iff _ _ hQ _).2 ⟨b, a, ha, by rw [hxe, inv_div]⟩
    have hx0 : (x : EH) ≠ 0 := by rw [hxe]; exact div_ne_zero ha0 hb0
    exact isUnit_of_inv_mem x hx0 hinv

include hj in

theorem isRegularLocalRing_sharpSliceLocalRing : IsRegularLocalRing (sharpSliceLocalRing P jH hP hc hVh hu epsh) := by
  haveI := isRegularLocalRing_sliceScaledNormalization P jH hP hj
  exact isRegularLocalRing_localizationAt _ _ (isPrime_Qsh P jH hP hc hVh hu epsh hj)

end Foliation.AllRanks.Local.Slicing
