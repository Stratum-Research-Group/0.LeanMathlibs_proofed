import Foliation.AllRanks.Local.Slicing.JacobianDataForDescent
import Foliation.AllRanks.Local.Slicing.DescentToSlice
import Foliation.AllRanks.Local.Slicing.DualDerivationsIndEtale
import Foliation.AllRanks.Local.Slicing.SliceSaturation
import Foliation.AllRanks.Local.Slicing.JacobianCriterionFibre

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

theorem isRegularLocalRing_quotient_of_dual_derivations {k : Type u} [CommRing k] {B : Type u} [CommRing B] [IsRegularLocalRing B] [Algebra k B] (n : ℕ)
    (y : Fin n → B) (hyB : ∀ j, y j ∈ maximalIdeal B) (d : Fin n → Derivation k B B)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) : IsRegularLocalRing (B ⧸ Ideal.span (Set.range y)) := by
  refine isRegularLocalRing_quotient_of_independent_mod_sq n _ hyB fun b hb i => ?_
  have h1 : d i (∑ j, b j * y j) ∈ maximalIdeal B := by
    have := CodimOne.PowerSeries.derivationMapsPowSuccToPow k B (d i) (maximalIdeal B) 1 _ (by rwa [one_add_one_eq_two])
    rwa [pow_one] at this
  rw [map_sum] at h1
  have e : ∑ j, d i (b j * y j) = ∑ j, y j * d i (b j) + b i := by
    simp only [Derivation.leibniz, smul_eq_mul, hd, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact add_comm _ _
  rw [e] at h1
  have h2 : ∑ j, y j * d i (b j) ∈ maximalIdeal B := Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hyB j)
  have := (maximalIdeal B).sub_mem h1 h2
  rwa [add_sub_cancel_left] at this

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
  {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω) (hj : P.IsSliceMap jH)

include hP hc hVh hu in

theorem completionFlow_completedSliceCoord : completionFlow Vh uth uth = 0 :=
  ((completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu).2.2.2.2.2.1 uth).2 (Ideal.mem_span_singleton_self uth)

theorem sharpSliceLocalMap_eq_chartLocalMap (z : P.chart.R) (hz : (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (h : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh) :
    sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨jH z, h⟩ = chartLocalMap P hP hc hVh hu epsh ⟨z, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh z.2⟩ := by
  rw [sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj z hz h, chartLocalMap_of]

theorem chartLocalMap_of_mem (z : E) (hz : z ∈ P.chart.R) :
    chartLocalMap P hP hc hVh hu epsh ⟨z, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh hz⟩ =
      toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp ⟨z, hz⟩)) :=
  chartLocalMap_of P hP hc hVh hu epsh ⟨z, hz⟩

theorem mem_chartSlicePrime_iff (z : P.chart.R) :
    z ∈ chartSlicePrime P hP hc hVh hu epsh ↔ epsh (completionFlow Vh uth (cmp z)) = 0 := by
  rw [RingHom.mem_ker, twistedEval_apply]

theorem sliceMap_mem_maximalIdeal_sharpSliceLocalRing (z : P.chart.R) (hz : (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hzq : z ∈ chartSlicePrime P hP hc hVh hu epsh)
    (h : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh) :
    haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
    (⟨jH z, h⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) ∈ maximalIdeal (sharpSliceLocalRing P jH hP hc hVh hu epsh) := by
  haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  have hQ := isPrime_Qsh P jH hP hc hVh hu epsh hj
  have hm : jH z ∈ P.sliceScaledNormalization jH := (mem_sliceScaledNormalization_iff P jH).2 ⟨z, hz, rfl⟩
  refine (mem_maximalIdeal_localizationAt_iff hQ _).2 ⟨⟨jH z, hm⟩, 1, ?_, fun h1 => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h1), ?_⟩
  · exact (mem_twistedPrimeSharp P jH hP hc hVh hu epsh _).2 ⟨z, rfl, (mem_chartSlicePrime_iff P hP hc hVh hu epsh z).1 hzq⟩
  · show jH z = jH z / ((1 : P.sliceScaledNormalization jH) : EH)
    rw [OneMemClass.coe_one, div_one]

theorem isRegularLocalRing_fibre_sharpSliceLocalMap :
    haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
    letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
    IsRegularLocalRing (localizedCompletion P.chart epsh ⧸ (maximalIdeal (sharpSliceLocalRing P jH hP hc hVh hu epsh)).map
      (algebraMap (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh))) := by
  haveI hOl := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  letI iOB : Algebra (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh) := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra

  have h1 := hP.2.2.1
  have h1R := hP.2.2.2.1
  obtain ⟨hreg, -⟩ := h1.2.2.2.2.2.2.2.1
  haveI : IsRegularLocalRing (scaledBoundaryNormalization P.chart P.boundaryScale) := hreg
  haveI := scaledBoundaryNormalization_essFiniteType P hP
  have hind : IsLocalIndEtaleOver (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R := h1R.2.2.1
  have hle : scaledBoundaryNormalization P.chart P.boundaryScale ≤ P.chart.R := hind.1
  have hqP := chartSlicePrime_isPrime P hP hc hVh hu epsh
  have hq : (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh)).IsPrime := Ideal.comap_isPrime _ _
  have hind' : IsLocalIndEtaleOver (localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh)))
      (chartLocalRingAtSlicePrime P hP hc hVh hu epsh) := isLocalIndEtaleOver_localizationAt_primeBelow hle hind _ hqP
  haveI : IsRegularLocalRing (localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh))) :=
    isRegularLocalRing_localizationAt _ _ hq
  haveI : Algebra.EssFiniteType k (localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh))) :=
    essFiniteType_localizationAt _ _ hq
  haveI := hP.1.satisfiesConditionsWithoutDensity.isAlgebraic
  haveI hTl : IsLocalRing (chartLocalRingAtSlicePrime P hP hc hVh hu epsh) := isLocalRing_localizationAt _ _ hqP
  haveI hSl : IsLocalRing (localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh))) :=
    isLocalRing_localizationAt _ _ hq
  have hfr : ∀ x ∈ D.K, ∃ a ∈ localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh)),
      ∃ b ∈ localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh)), b ≠ 0 ∧ x = a / b := fun x hx => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_scaledBoundaryNormalization_of_mem_K P hP x hx
    exact ⟨a, le_localizationAt _ _ hq ha, b, le_localizationAt _ _ hq hb, hb0, rfl⟩
  set T := chartLocalRingAtSlicePrime P hP hc hVh hu epsh with hTdef
  set S := localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle (chartSlicePrime P hP hc hVh hu epsh)) with hSdef
  obtain ⟨m, y, θ, hspanS, hspanT, hθT, hθy⟩ := exists_dual_derivations_of_indEtale D.K hind' hfr
  have hST : S ≤ T := hind'.1

  have hutO : P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale := ut_mem_scaledBoundaryNormalization P hP
  have hutR : P.sliceElement ∈ P.chart.R := hle hutO
  have hcmpu : cmp ⟨P.sliceElement, hutR⟩ = uth := hu.choose_spec
  have hutq : (⟨P.sliceElement, hutR⟩ : P.chart.R) ∈ chartSlicePrime P hP hc hVh hu epsh := by
    rw [mem_chartSlicePrime_iff, hcmpu, completionFlow_completedSliceCoord P hP hc hVh hu, map_zero]
  have hutm : (⟨P.sliceElement, le_localizationAt _ _ hq hutO⟩ : S) ∈ maximalIdeal S := by
    refine (mem_maximalIdeal_localizationAt_iff hq _).2 ⟨⟨P.sliceElement, hutO⟩, 1, hutq, fun h1 => hq.ne_top ((Ideal.eq_top_iff_one _).2 h1), ?_⟩
    show P.sliceElement = P.sliceElement / ((1 : scaledBoundaryNormalization P.chart P.boundaryScale) : E)
    rw [OneMemClass.coe_one, div_one]
  rw [← hspanS] at hutm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hutm
  have hutE : P.sliceElement = ∑ j, (a j : E) * (y j : E) := by
    have := congrArg Subtype.val ha
    rw [AddSubmonoidClass.coe_finsetSum] at this
    simp only [smul_eq_mul, Subalgebra.coe_mul] at this
    exact this.symm

  obtain ⟨-, hVlam, hVu, -, -⟩ := v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP
  have hVT : ∀ t ∈ T, P.normalizedDerivation t ∈ T := derivation_mem_localizationAt hqP hVlam.1
  have hyT : ∀ j, (⟨(y j : E), hST (y j).2⟩ : T) ∈ maximalIdeal T := fun j => hspanT ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, (⟨(a i0 : E), hST (a i0).2⟩ : T) ∉ maximalIdeal T := by
    by_contra hall
    push_neg at hall
    have e1 : (1 : T) = ∑ j, ((⟨P.normalizedDerivation (a j), hVT _ (hST (a j).2)⟩ : T) * ⟨(y j : E), hST (y j).2⟩ +
        ⟨(a j : E), hST (a j).2⟩ * ⟨P.normalizedDerivation (y j), hVT _ (hST (y j).2)⟩) := by
      apply Subtype.ext
      rw [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum]
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
      rw [← hVu, hutE, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have hmem : (1 : T) ∈ maximalIdeal T := by
      rw [e1]
      exact Ideal.sum_mem _ fun j _ => Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hyT j)) (Ideal.mul_mem_right _ _ (hall j))
    exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).2 hmem)

  have hcT : θ i0 P.sliceElement ∈ T := hθT i0 _ (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh hutR)
  have hcu : IsUnit (⟨θ i0 P.sliceElement, hcT⟩ : T) := by
    by_contra hnu
    have hcm : (⟨θ i0 P.sliceElement, hcT⟩ : T) ∈ maximalIdeal T := (mem_maximalIdeal _).2 hnu
    apply hi0
    have e2 : (⟨(a i0 : E), hST (a i0).2⟩ : T) = ⟨θ i0 P.sliceElement, hcT⟩ -
        ∑ l, (⟨(y l : E), hST (y l).2⟩ : T) * ⟨θ i0 (a l), hθT i0 _ (hST (a l).2)⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum]
      simp only [Subalgebra.coe_mul]
      have hl : ∀ l, θ i0 ((a l : E) * (y l : E)) =
          (if i0 = l then (a l : E) else 0) + (y l : E) * θ i0 (a l) := fun l => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hθy]
        split_ifs <;> ring
      rw [hutE, map_sum]
      simp only [hl, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [e2]
    exact Ideal.sub_mem _ hcm (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hyT l))
  obtain ⟨hc0, hcinv⟩ := ne_zero_and_inv_mem_of_isUnit hcu

  let θ2 : Fin m → Derivation k E E := fun i => θ i - (θ i P.sliceElement * (θ i0 P.sliceElement)⁻¹) • θ i0
  have hθ2 : ∀ i t, θ2 i t = θ i t - θ i P.sliceElement * (θ i0 P.sliceElement)⁻¹ * θ i0 t := fun i t => by
    simp only [θ2, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  have hθ2T : ∀ i, ∀ t ∈ T, θ2 i t ∈ T := fun i t ht => by
    rw [hθ2]
    exact T.sub_mem (hθT i t ht) (T.mul_mem (T.mul_mem (hθT i _ (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh hutR)) hcinv)
      (hθT i0 t ht))
  have hθ2u : ∀ i, θ2 i P.sliceElement = 0 := fun i => by
    rw [hθ2, mul_assoc, inv_mul_cancel₀ hc0, mul_one, sub_self]
  have hθ2y : ∀ i j, j ≠ i0 → θ2 i (y j) = if i = j then 1 else 0 := fun i j hj => by
    rw [hθ2, hθy, hθy i0 j, if_neg (Ne.symm hj), mul_zero, sub_zero]
  choose Dd hDd using fun i => exists_derivation_localizedCompletion_extending P hP hc hVh hu epsh (hθ2T i) (hθ2u i)

  let yT : Fin m → localizedCompletion P.chart epsh := fun j => chartLocalMap P hP hc hVh hu epsh ⟨(y j : E), hST (y j).2⟩

  have hyfrac : ∀ j, ∃ a0 b0 : scaledBoundaryNormalization P.chart P.boundaryScale, (⟨(a0 : E), hle a0.2⟩ : P.chart.R) ∈ chartSlicePrime P hP hc hVh hu epsh ∧
      (⟨(b0 : E), hle b0.2⟩ : P.chart.R) ∉ chartSlicePrime P hP hc hVh hu epsh ∧
      yT j * chartLocalMap P hP hc hVh hu epsh ⟨(b0 : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh (hle b0.2)⟩ =
        chartLocalMap P hP hc hVh hu epsh ⟨(a0 : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh (hle a0.2)⟩ := fun j => by
    have hym : y j ∈ maximalIdeal S := hspanS ▸ Ideal.subset_span ⟨j, rfl⟩
    obtain ⟨a0, b0, ha0, hb0, hab0⟩ := (mem_maximalIdeal_localizationAt_iff hq (y j)).1 hym
    have hb0E : ((b0 : scaledBoundaryNormalization P.chart P.boundaryScale) : E) ≠ 0 := coe_ne_zero_of_not_mem_prime _ _ hq hb0
    refine ⟨a0, b0, ha0, hb0, ?_⟩
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show (y j : E) * b0 = a0
    rw [hab0, div_mul_cancel₀ _ hb0E]
  have hyB : ∀ j, yT j ∈ maximalIdeal (localizedCompletion P.chart epsh) := fun j => by
    obtain ⟨a0, b0, ha0, hb0, he⟩ := hyfrac j
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu'
    have hu2 := he ▸ hu'.mul (isUnit_chartLocalMap P hP hc hVh hu epsh hb0)
    rw [chartLocalMap_of_mem P hP hc hVh hu epsh _ (hle a0.2)] at hu2
    exact not_isUnit_toPowerSeriesLocalization_of_eq_zero P epsh ((mem_chartSlicePrime_iff P hP hc hVh hu epsh _).1 ha0) hu2

  have hsum0 : ∑ j, chartLocalMap P hP hc hVh hu epsh ⟨(a j : E), hST (a j).2⟩ * yT j = 0 := by
    have e : (⟨P.sliceElement, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh hutR⟩ : T) =
        ∑ j, (⟨(a j : E), hST (a j).2⟩ : T) * ⟨(y j : E), hST (y j).2⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [Subalgebra.coe_mul]
      exact hutE
    have h0 := congrArg (chartLocalMap P hP hc hVh hu epsh) e
    rw [map_sum] at h0
    simp only [map_mul] at h0
    rw [← h0, chartLocalMap_of_mem P hP hc hVh hu epsh _ hutR, hcmpu, completionFlow_completedSliceCoord P hP hc hVh hu, map_zero]
  have haU : IsUnit (chartLocalMap P hP hc hVh hu epsh ⟨(a i0 : E), hST (a i0).2⟩) := by
    have : IsUnit (⟨(a i0 : E), hST (a i0).2⟩ : T) := by
      by_contra h; exact hi0 ((mem_maximalIdeal _).2 h)
    exact this.map _
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i0.pos; omega⟩
  let e : Fin m' → Fin (m' + 1) := i0.succAbove
  have hy0 : yT i0 ∈ Ideal.span (Set.range fun j : Fin m' => yT (e j)) := by
    rw [Fin.sum_univ_succAbove _ i0] at hsum0
    have h1 := eq_neg_of_add_eq_zero_left hsum0
    have h2 : yT i0 = ↑haU.unit⁻¹ * (chartLocalMap P hP hc hVh hu epsh ⟨(a i0 : E), hST (a i0).2⟩ * yT i0) := by
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [h2, h1]
    exact Ideal.mul_mem_left _ _ ((Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
  have hall : Ideal.span (Set.range yT) ≤ Ideal.span (Set.range fun j : Fin m' => yT (e j)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj0 : j = i0
    · subst hj0; exact hy0
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj0
      exact Ideal.subset_span ⟨j', rfl⟩
  have hd : ∀ i j : Fin m', Dd (e i) (yT (e j)) = if i = j then 1 else 0 := fun i j => by
    show Dd (e i) (chartLocalMap P hP hc hVh hu epsh ⟨(y (e j) : E), hST (y (e j)).2⟩) = _
    rw [hDd]
    have hv : (⟨θ2 (e i) (y (e j) : E), hθ2T (e i) _ (hST (y (e j)).2)⟩ : T) = if i = j then 1 else 0 := by
      apply Subtype.ext
      show θ2 (e i) ((y (e j) : S) : E) = ((if i = j then (1 : T) else 0 : T) : E)
      rw [hθ2y (e i) (e j) (Fin.succAbove_ne i0 j)]
      by_cases hij : i = j
      · rw [if_pos (congrArg e hij), if_pos hij]; rfl
      · rw [if_neg (fun h => hij (Fin.succAbove_right_injective h)), if_neg hij]; rfl
    rw [hv]
    split_ifs <;> simp
  have hQ := isPrime_Qsh P jH hP hc hVh hu epsh hj
  have hI : (maximalIdeal (sharpSliceLocalRing P jH hP hc hVh hu epsh)).map (algebraMap (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh)) =
      Ideal.span (Set.range fun j : Fin m' => yT (e j)) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      obtain ⟨A, B', hA, hB', hx'⟩ := (mem_maximalIdeal_localizationAt_iff hQ x).1 hx
      obtain ⟨z, hzO, hzA⟩ := (mem_sliceScaledNormalization_iff P jH).1 A.2
      have hzq : z ∈ chartSlicePrime P hP hc hVh hu epsh := by
        obtain ⟨z', hz'A, hz'0⟩ := (mem_twistedPrimeSharp P jH hP hc hVh hu epsh A).1 hA
        rw [RingHom.mem_ker, twistedEval_eq_of_slice_eq P jH hP hc hVh hu epsh hj (hzA.trans hz'A.symm), twistedEval_apply]
        exact hz'0
      have hzS : (⟨(z : E), le_localizationAt _ _ hq hzO⟩ : S) ∈ maximalIdeal S := by
        refine (mem_maximalIdeal_localizationAt_iff hq _).2 ⟨⟨z, hzO⟩, 1, hzq, fun h1 => hq.ne_top ((Ideal.eq_top_iff_one _).2 h1), ?_⟩
        show (z : E) = (z : E) / ((1 : scaledBoundaryNormalization P.chart P.boundaryScale) : E)
        rw [OneMemClass.coe_one, div_one]
      rw [← hspanS] at hzS
      obtain ⟨cz, hcz⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hzS
      have hzT : chartLocalMap P hP hc hVh hu epsh ⟨(z : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh z.2⟩ ∈ Ideal.span (Set.range yT) := by
        have ez : (⟨(z : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh z.2⟩ : T) =
            ∑ j, (⟨(cz j : E), hST (cz j).2⟩ : T) * ⟨(y j : E), hST (y j).2⟩ := by
          apply Subtype.ext
          have := congrArg Subtype.val hcz
          rw [AddSubmonoidClass.coe_finsetSum] at this
          simp only [smul_eq_mul, Subalgebra.coe_mul] at this
          rw [AddSubmonoidClass.coe_finsetSum]
          simp only [Subalgebra.coe_mul]
          exact this.symm
        rw [ez, map_sum]
        exact Ideal.sum_mem _ fun j _ => by
          rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
      have hAO : (A : EH) ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh := le_localizationAt _ _ hQ A.2
      have hBO : (B' : EH) ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh := le_localizationAt _ _ hQ B'.2
      have hB0 : (B' : EH) ≠ 0 := coe_ne_zero_of_not_mem_prime _ _ hQ hB'
      have hxB : x * ⟨B', hBO⟩ = ⟨A, hAO⟩ := Subtype.ext (by
        show (x : EH) * B' = A
        rw [hx', div_mul_cancel₀ _ hB0])
      have hBu : IsUnit (⟨(B' : EH), hBO⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) :=
        isUnit_of_inv_mem _ hB0 ((mem_localizationAt_iff _ _ hQ _).2 ⟨1, B', hB', by rw [OneMemClass.coe_one, one_div]⟩)
      have hιA : sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨A, hAO⟩ =
          chartLocalMap P hP hc hVh hu epsh ⟨(z : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh z.2⟩ := by
        have e0 : (⟨(A : EH), hAO⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) = ⟨jH z, hzA ▸ hAO⟩ := Subtype.ext hzA.symm
        rw [e0, sharpSliceLocalMap_eq_chartLocalMap P jH hP hc hVh hu epsh hj z hzO]
      have hBu' := hBu.map (sharpSliceLocalMap P jH hP hc hVh hu epsh hj)
      have h2 := congrArg (sharpSliceLocalMap P jH hP hc hVh hu epsh hj) hxB
      rw [map_mul, hιA] at h2
      have h3 : sharpSliceLocalMap P jH hP hc hVh hu epsh hj x =
          chartLocalMap P hP hc hVh hu epsh ⟨(z : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh z.2⟩ * ↑hBu'.unit⁻¹ := by
        rw [← h2, mul_assoc, IsUnit.mul_val_inv, mul_one]
      show sharpSliceLocalMap P jH hP hc hVh hu epsh hj x ∈ _
      rw [h3]
      exact Ideal.mul_mem_right _ _ (hall hzT)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨a0, b0, ha0, hb0, he0⟩ := hyfrac (e j)
      have ha0O : jH ⟨(a0 : E), hle a0.2⟩ ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
        le_localizationAt _ _ hQ ((mem_sliceScaledNormalization_iff P jH).2 ⟨_, a0.2, rfl⟩)
      have hmem := sliceMap_mem_maximalIdeal_sharpSliceLocalRing P jH hP hc hVh hu epsh hj ⟨(a0 : E), hle a0.2⟩ a0.2 ha0 ha0O
      have h1 : chartLocalMap P hP hc hVh hu epsh ⟨(a0 : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh (hle a0.2)⟩ ∈
          (maximalIdeal (sharpSliceLocalRing P jH hP hc hVh hu epsh)).map (algebraMap (sharpSliceLocalRing P jH hP hc hVh hu epsh) (localizedCompletion P.chart epsh)) := by
        have := sharpSliceLocalMap_eq_chartLocalMap P jH hP hc hVh hu epsh hj ⟨(a0 : E), hle a0.2⟩ a0.2 ha0O
        rw [← this]
        exact Ideal.mem_map_of_mem _ hmem
      have hbU := isUnit_chartLocalMap P hP hc hVh hu epsh hb0
      have h2 : yT (e j) = chartLocalMap P hP hc hVh hu epsh ⟨(a0 : E), chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh (hle a0.2)⟩ *
          ↑hbU.unit⁻¹ := by
        rw [← he0, mul_assoc, IsUnit.mul_val_inv, mul_one]
      show yT (e j) ∈ _
      rw [h2]
      exact Ideal.mul_mem_right _ _ h1
  rw [hI]
  exact isRegularLocalRing_quotient_of_dual_derivations (k := k) m' (fun j => yT (e j)) (fun j => hyB (e j)) (fun i => Dd (e i)) hd

end Foliation.AllRanks.Local.Slicing
