import Foliation.AllRanks.Local.Slicing.DescentToSlice
import Foliation.AllRanks.Local.Slicing.CompletionFlatOverInvariants
import Foliation.AllRanks.Local.Slicing.SliceLocalIndEtale
import Foliation.AllRanks.Local.Slicing.KummerStandardEtale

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

noncomputable def sliceRingToRhatV : P.sliceRing jH →+* P.flowInvariants Vh :=
  (sliceRingToCompletion P jH hP hc hVh hu hj).codRestrict (P.flowInvariants Vh) (fun w => by
    obtain ⟨z, rfl⟩ := toSliceRing_surjective P jH w
    rw [sliceRingToCompletion_toSliceRing]
    exact (completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu).2.2.1 _)

theorem sliceRingToRhatV_toSliceRing (z : P.chart.R) : (sliceRingToRhatV P jH hP hc hVh hu hj (toSliceRing P jH z) : ChartCompletion P.chart) = completionFlow Vh uth (cmp z) :=
  sliceRingToCompletion_toSliceRing P jH hP hc hVh hu hj z

include hj in
theorem toSliceRing_sliceCoord (h : P.sliceElement ∈ P.chart.R) : toSliceRing P jH ⟨P.sliceElement, h⟩ = 0 :=
  Subtype.ext ((hj.2.1 _).2 ⟨1, P.chart.R.one_mem, by simp⟩)

theorem flat_sliceRingToRhatV : letI := (sliceRingToRhatV P jH hP hc hVh hu hj).toAlgebra; Module.Flat (P.sliceRing jH) (P.flowInvariants Vh) := by
  letI iRH : Algebra (P.sliceRing jH) (P.flowInvariants Vh) := (sliceRingToRhatV P jH hP hc hVh hu hj).toAlgebra
  letI iR : Algebra P.chart.R (P.sliceRing jH) := (toSliceRing P jH).toAlgebra
  letI iRS : Algebra P.chart.R (P.flowInvariants Vh) := ((sliceRingToRhatV P jH hP hc hVh hu hj).comp (toSliceRing P jH)).toAlgebra
  haveI : IsScalarTower P.chart.R (P.sliceRing jH) (P.flowInvariants Vh) := IsScalarTower.of_algebraMap_eq fun z => rfl
  letI iRh : Algebra P.chart.R (ChartCompletion P.chart) := cmp.toAlgebra
  haveI : Module.Flat P.chart.R (ChartCompletion P.chart) := flat_chartCompletionMap hP.1.isOfRationalType.1.isHenselizationAtOrigin cmp hc
  obtain ⟨-, -, hVΦ, hsub, hid, -, -, -, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  have hu' := hu
  obtain ⟨hut, hcu⟩ := hu'
  let Φs : ChartCompletion P.chart →+* P.flowInvariants Vh := (phiLRingHom P hP hc hVh hu).codRestrict _ (fun x => hVΦ x)
  have hΦs : ∀ x, (Φs x : ChartCompletion P.chart) = completionFlow Vh uth x := fun x => rfl
  let f : ChartCompletion P.chart →ₗ[P.chart.R] P.flowInvariants Vh :=
    { toFun := Φs
      map_add' := map_add Φs
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        apply Subtype.ext
        rw [hΦs, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, sliceRingToRhatV_toSliceRing] }
  have hf : ∀ x, f x = Φs x := fun x => rfl
  have hB : IsBaseChange (P.sliceRing jH) f := by
    refine IsBaseChange.of_lift_unique f fun Q _ _ _ _ g => ?_
    have hkill : ∀ x ∈ Ideal.span {uth}, g x = 0 := by
      intro x hx
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      have e : t * uth = (⟨P.sliceElement, hut⟩ : P.chart.R) • t := by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hcu, mul_comm]
      rw [e, g.map_smul, ← IsScalarTower.algebraMap_smul (P.sliceRing jH), RingHom.algebraMap_toAlgebra,
        toSliceRing_sliceCoord P jH hj hut, zero_smul]
    let g' : P.flowInvariants Vh →ₗ[P.sliceRing jH] Q :=
      { toFun := fun s => g (s : ChartCompletion P.chart)
        map_add' := fun a b => by simp only [Subalgebra.coe_add, map_add]
        map_smul' := fun h s => by
          obtain ⟨z, rfl⟩ := toSliceRing_surjective P jH h
          rw [RingHom.id_apply]
          have e1 : ((toSliceRing P jH z • s : P.flowInvariants Vh) : ChartCompletion P.chart) =
              cmp z * (s : ChartCompletion P.chart) + (completionFlow Vh uth (cmp z) - cmp z) * (s : ChartCompletion P.chart) := by
            rw [Algebra.smul_def, Subalgebra.coe_mul, RingHom.algebraMap_toAlgebra, sliceRingToRhatV_toSliceRing]
            ring
          rw [e1, map_add, hkill _ (Ideal.mul_mem_right _ _ (hsub _)), add_zero]
          have e2 : cmp z * (s : ChartCompletion P.chart) = z • (s : ChartCompletion P.chart) := by
            rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
          rw [e2, g.map_smul, ← IsScalarTower.algebraMap_smul (P.sliceRing jH), RingHom.algebraMap_toAlgebra] }
    refine ⟨g', ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      show g (Φs x : ChartCompletion P.chart) = g x
      rw [hΦs, ← sub_add_cancel (completionFlow Vh uth x) x, map_add, hkill _ (hsub x), zero_add]
    · intro g'' hg''
      apply LinearMap.ext
      intro s
      have h1 : f s = s := Subtype.ext (by rw [hf, hΦs]; exact hid _ s.2)
      have h2 := LinearMap.congr_fun hg'' (s : ChartCompletion P.chart)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars] at h2
      rw [h1] at h2
      exact h2
  exact Module.Flat.isBaseChange P.chart.R (P.sliceRing jH) (ChartCompletion P.chart) (P.flowInvariants Vh) hB

theorem flat_sharpSliceMap : letI := (sharpSliceMap P jH hP hc hVh hu epsh hj).toAlgebra; Module.Flat (P.sliceScaledNormalization jH) (localizedCompletion P.chart epsh) := by
  haveI := isRegularLocalRing_sliceScaledNormalization P jH hP hj
  obtain ⟨hle, hLIE⟩ := isLocalIndEtaleOver_sliceScaledNormalization_RH P jH hP hj
  letI a1 : Algebra (P.sliceScaledNormalization jH) (P.sliceRing jH) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Module.FaithfullyFlat (P.sliceScaledNormalization jH) (P.sliceRing jH) := faithfullyFlat_of_localIndEtale hLIE
  letI a2 : Algebra (P.sliceRing jH) (P.flowInvariants Vh) := (sliceRingToRhatV P jH hP hc hVh hu hj).toAlgebra
  haveI : Module.Flat (P.sliceRing jH) (P.flowInvariants Vh) := flat_sliceRingToRhatV P jH hP hc hVh hu hj
  letI a12 : Algebra (P.sliceScaledNormalization jH) (P.flowInvariants Vh) :=
    ((sliceRingToRhatV P jH hP hc hVh hu hj).comp (Subalgebra.inclusion hle).toRingHom).toAlgebra
  haveI : IsScalarTower (P.sliceScaledNormalization jH) (P.sliceRing jH) (P.flowInvariants Vh) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Flat (P.sliceScaledNormalization jH) (P.flowInvariants Vh) := Module.Flat.trans (P.sliceScaledNormalization jH) (P.sliceRing jH) (P.flowInvariants Vh)
  haveI : Module.Flat (P.flowInvariants Vh) (ChartCompletion P.chart) := flat_over_flowInvariants P hP hc hVh hu
  letI a13 : Algebra (P.sliceScaledNormalization jH) (ChartCompletion P.chart) :=
    ((sliceRingToCompletion P jH hP hc hVh hu hj).comp (Subalgebra.inclusion hle).toRingHom).toAlgebra
  haveI : IsScalarTower (P.sliceScaledNormalization jH) (P.flowInvariants Vh) (ChartCompletion P.chart) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Flat (P.sliceScaledNormalization jH) (ChartCompletion P.chart) := Module.Flat.trans (P.sliceScaledNormalization jH) (P.flowInvariants Vh) (ChartCompletion P.chart)
  haveI : IsLocalization.AtPrime (localizedCompletion P.chart epsh) (RingHom.ker epsh) := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  haveI : Module.Flat (ChartCompletion P.chart) (localizedCompletion P.chart epsh) := IsLocalization.flat (localizedCompletion P.chart epsh) (RingHom.ker epsh).primeCompl
  letI a14 : Algebra (P.sliceScaledNormalization jH) (localizedCompletion P.chart epsh) := (sharpSliceMap P jH hP hc hVh hu epsh hj).toAlgebra
  haveI : IsScalarTower (P.sliceScaledNormalization jH) (ChartCompletion P.chart) (localizedCompletion P.chart epsh) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Flat.trans (P.sliceScaledNormalization jH) (ChartCompletion P.chart) (localizedCompletion P.chart epsh)

theorem flat_sharpSliceLocalMap : letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra;
    Module.Flat (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) := by
  letI := sharpSliceLocalRingAlgebra P jH hP hc hVh hu epsh hj
  haveI := isPrime_Qsh P jH hP hc hVh hu epsh hj
  haveI := isLocalization_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  letI iOB : Algebra (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
  letI iSB : Algebra (P.sliceScaledNormalization jH) (localizedCompletion P.chart epsh) := (sharpSliceMap P jH hP hc hVh hu epsh hj).toAlgebra
  haveI : Module.Flat (P.sliceScaledNormalization jH) (localizedCompletion P.chart epsh) := flat_sharpSliceMap P jH hP hc hVh hu epsh hj
  haveI : IsScalarTower (P.sliceScaledNormalization jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) :=
    IsScalarTower.of_algebraMap_eq fun a => (sharpSliceLocalMap_of P jH hP hc hVh hu epsh hj a).symm
  exact (Module.flat_iff_of_isLocalization (sharpSliceLocalRing P jH hP hc hVh hu epsh) (twistedPrimeSharp P jH hP hc hVh hu epsh).primeCompl
    (localizedCompletion P.chart epsh)).mpr inferInstance

theorem localizedCompletionFlatOverSlice {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    LocalizedCompletionFlatOverSlice k Ω := by
  intro n ρ E _ _ D P hP _ EH _ _ jH hj cmp hc Vh hVh uth hu epsh _
  exact flat_sharpSliceLocalMap P jH hP hc hVh hu epsh hj

end Foliation.AllRanks.Local.Slicing
