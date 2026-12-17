import Foliation.AllRanks.Local.Slicing.SliceToCompletionMap
import Foliation.AllRanks.Local.Slicing.TransversalConjugation
import Foliation.AllRanks.Local.Slicing.ChartLocalizationDenominators

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Loc

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_maximalIdeal_localizationAt_iff {A : Subalgebra k E} {q : Ideal A} (hq : q.IsPrime) [IsLocalRing (localizationAt A q)]
    (x : localizationAt A q) : x ∈ maximalIdeal (localizationAt A q) ↔ ∃ a b : A, a ∈ q ∧ b ∉ q ∧ (x : E) = a / b := by
  constructor
  · intro hx
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff A q hq (x : E)).1 x.2
    refine ⟨a, b, ?_, hb, hab⟩
    by_contra ha
    apply (mem_maximalIdeal _).1 hx
    have ha0 : (a : E) ≠ 0 := coe_ne_zero_of_not_mem_prime A q hq ha
    have hb0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_prime A q hq hb
    refine isUnit_of_inv_mem x (by rw [hab]; exact div_ne_zero ha0 hb0) ?_
    exact (mem_localizationAt_iff A q hq _).2 ⟨b, a, ha, by rw [hab, inv_div]⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨hx0, hinv⟩ := ne_zero_and_inv_mem_of_isUnit hu
    obtain ⟨c, d, hd, hcd⟩ := (mem_localizationAt_iff A q hq _).1 hinv
    have hb0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_prime A q hq hb
    have hd0 : (d : E) ≠ 0 := coe_ne_zero_of_not_mem_prime A q hq hd
    have ha0 : (a : E) ≠ 0 := by intro h; apply hx0; rw [hab, h, zero_div]
    have e : a * c = b * d := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
      rw [hab, inv_div] at hcd
      field_simp at hcd
      linear_combination (-1 : E) * hcd
    have : b * d ∈ q := e ▸ q.mul_mem_right c ha
    rcases hq.mem_or_mem this with h | h
    · exact hb h
    · exact hd h

theorem derivation_mem_localizationAt {A : Subalgebra k E} {q : Ideal A} (hq : q.IsPrime) {θ : Derivation k E E}
    (hθ : ∀ a ∈ A, θ a ∈ A) : ∀ x ∈ localizationAt A q, θ x ∈ localizationAt A q := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff A q hq x).1 hx
  have hb0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_prime A q hq hb
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
  refine (mem_localizationAt_iff A q hq _).2 ⟨⟨(b : E) * θ a - (a : E) * θ b, A.sub_mem (A.mul_mem b.2 (hθ _ a.2))
    (A.mul_mem a.2 (hθ _ b.2))⟩, b ^ 2, fun h => hb (hq.mem_of_pow_mem 2 h), ?_⟩
  push_cast
  ring

end Loc

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ)

section Den

include hP in

theorem exists_common_denominator_localizationAt (Q : Ideal P.chart.R) (hQ : Q.IsPrime) {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : ∀ i, v i ∈ localizationAt P.chart.R Q) : ∃ s : P.chart.R, s ∉ Q ∧ ∀ i, (s : E) * v i ∈ P.chart.R := by
  classical
  choose a b hb he using fun i => (mem_localizationAt_iff P.chart.R Q hQ (v i)).1 (hv i)
  refine ⟨∏ i, b i, ?_, fun i => ?_⟩
  · intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hb i hi
  · have hb0 : ((b i : P.chart.R) : E) ≠ 0 := coe_ne_zero_of_not_mem_prime P.chart.R Q hQ (hb i)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), he i, Subalgebra.coe_mul, mul_assoc,
      mul_div_cancel₀ _ hb0]
    exact P.chart.R.mul_mem (∏ j ∈ Finset.univ.erase i, b j).2 (a i).2

include hP in

theorem exists_denominator_derivation_localizationAt (Q : Ideal P.chart.R) (hQ : Q.IsPrime) {θ : Derivation k E E} (hθ : ∀ z ∈ localizationAt P.chart.R Q, θ z ∈ localizationAt P.chart.R Q) :
    ∃ s : P.chart.R, s ∉ Q ∧ ∀ z ∈ P.chart.R, (s : E) * θ z ∈ P.chart.R := by
  classical
  haveI := scaledBoundaryNormalization_essFiniteType P hP
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k (scaledBoundaryNormalization P.chart P.boundaryScale)).mp inferInstance
  have hOR : ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, z ∈ P.chart.R := fun z hz => scaledBoundaryNormalization_le_R P hP hz
  obtain ⟨s, hs, hsv⟩ := exists_common_denominator_localizationAt P hP Q hQ (fun l : σ => θ ((l : scaledBoundaryNormalization P.chart P.boundaryScale) : E))
    (fun l => hθ _ (le_localizationAt P.chart.R Q hQ (hOR _ (l : scaledBoundaryNormalization P.chart P.boundaryScale).2)))
  refine ⟨s, hs, ?_⟩
  have hOs : ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ((s : E) • θ) z ∈ P.chart.R :=
    derivation_apply_mem_of_localization_generators (A := scaledBoundaryNormalization P.chart P.boundaryScale) (B := P.chart.R) (fun z hz => hOR z hz) (σ : Set (scaledBoundaryNormalization P.chart P.boundaryScale)) (by
      intro z; obtain ⟨t, ht, hu, hzt⟩ := hσ z; exact ⟨t, ht, hu, hzt⟩) ((s : E) • θ) (by
      intro l hl
      rw [Derivation.smul_apply, smul_eq_mul]
      exact hsv ⟨l, hl⟩)
  intro z hz
  have := derivation_mapsTo_of_isLocalIndEtaleOver_of_mapsTo_into hP.2.2.2.1.2.2.1 hOs z hz
  rwa [Derivation.smul_apply, smul_eq_mul] at this

end Den

variable {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω)

noncomputable abbrev chartSlicePrime : Ideal P.chart.R := RingHom.ker (twistedEval P hP hc hVh hu epsh)

theorem chartSlicePrime_isPrime : (chartSlicePrime P hP hc hVh hu epsh).IsPrime := RingHom.ker_isPrime _

instance instIsPrimeChartSlicePrime : (chartSlicePrime P hP hc hVh hu epsh).IsPrime := chartSlicePrime_isPrime P hP hc hVh hu epsh

noncomputable abbrev chartLocalRingAtSlicePrime : Subalgebra k E := localizationAt P.chart.R (chartSlicePrime P hP hc hVh hu epsh)

theorem chart_le_chartLocalRingAtSlicePrime : P.chart.R ≤ chartLocalRingAtSlicePrime P hP hc hVh hu epsh := le_localizationAt _ _ (chartSlicePrime_isPrime P hP hc hVh hu epsh)

theorem isUnit_completionSliceRetraction_of_not_mem (s : (chartSlicePrime P hP hc hVh hu epsh).primeCompl) :
    IsUnit ((toPowerSeriesLocalization (k := k) (RingHom.ker epsh)).comp (completionSliceRetraction P hP hc hVh hu) s) := by
  refine isUnit_toPowerSeriesLocalization_of_ne_zero P epsh fun h0 => s.2 ?_
  show twistedEval P hP hc hVh hu epsh s = 0
  rw [twistedEval_apply]; exact h0

noncomputable def chartLocalMap : chartLocalRingAtSlicePrime P hP hc hVh hu epsh →+* localizedCompletion P.chart epsh :=
  letI := (Subalgebra.inclusion (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh)).toRingHom.toAlgebra
  haveI := chartSlicePrime_isPrime P hP hc hVh hu epsh
  haveI := isLocalization_localizationAt P.chart.R _ (chartSlicePrime_isPrime P hP hc hVh hu epsh)
  IsLocalization.lift (M := (chartSlicePrime P hP hc hVh hu epsh).primeCompl) (isUnit_completionSliceRetraction_of_not_mem P hP hc hVh hu epsh)

theorem chartLocalMap_of (z : P.chart.R) :
    chartLocalMap P hP hc hVh hu epsh ⟨z, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh z.2⟩ = toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)) := by
  letI := (Subalgebra.inclusion (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh)).toRingHom.toAlgebra
  haveI := chartSlicePrime_isPrime P hP hc hVh hu epsh
  haveI := isLocalization_localizationAt P.chart.R _ (chartSlicePrime_isPrime P hP hc hVh hu epsh)
  exact IsLocalization.lift_eq (M := (chartSlicePrime P hP hc hVh hu epsh).primeCompl) (S := chartLocalRingAtSlicePrime P hP hc hVh hu epsh)
    (isUnit_completionSliceRetraction_of_not_mem P hP hc hVh hu epsh) z

theorem isUnit_chartLocalMap {s : P.chart.R} (hs : s ∉ chartSlicePrime P hP hc hVh hu epsh) :
    IsUnit (chartLocalMap P hP hc hVh hu epsh ⟨s, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh s.2⟩) := by
  rw [chartLocalMap_of]; exact isUnit_completionSliceRetraction_of_not_mem P hP hc hVh hu epsh ⟨s, hs⟩

theorem exists_derivation_localizedCompletion_extending {θ : Derivation k E E} (hθT : ∀ t ∈ chartLocalRingAtSlicePrime P hP hc hVh hu epsh, θ t ∈ chartLocalRingAtSlicePrime P hP hc hVh hu epsh)
    (hθu : θ P.sliceElement = 0) :
    ∃ Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh), ∀ (t : E) (ht : t ∈ chartLocalRingAtSlicePrime P hP hc hVh hu epsh),
      Dd (chartLocalMap P hP hc hVh hu epsh ⟨t, ht⟩) = chartLocalMap P hP hc hVh hu epsh ⟨θ t, hθT t ht⟩ := by
  have hq := chartSlicePrime_isPrime P hP hc hVh hu epsh
  obtain ⟨s, hs, hR⟩ := exists_denominator_derivation_localizationAt P hP _ hq hθT
  have hA : ∀ z ∈ P.chart.R, ((s : E) • θ) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR z hz
  obtain ⟨W, hW⟩ := exists_isCompletionDerivationExtension_of_mapsTo_chartRing P hP hc hA
  have hu' := hu
  obtain ⟨hut, hcu⟩ := hu'
  have hWu : W uth = 0 := by
    have h0 : ((s : E) • θ) P.sliceElement ∈ P.chart.R := hA _ hut
    rw [← hcu, hW ⟨P.sliceElement, hut⟩ h0]
    have : (⟨((s : E) • θ) P.sliceElement, h0⟩ : P.chart.R) = 0 := Subtype.ext (by
      show ((s : E) • θ) P.sliceElement = 0
      rw [Derivation.smul_apply, hθu, smul_zero])
    rw [this, map_zero]
  set Y := conjugatedDerivation Vh W uth (completedSliceCoord_mem_varsIdeal P hP hc hVh hu) with hYdef
  have hY : ∀ f, Y (completionFlow Vh uth f) = completionFlow Vh uth (W f) := fun f => conjugatedDerivation_completionFlow P hP hc hVh hu W hWu f
  have hsu := isUnit_chartLocalMap P hP hc hVh hu epsh hs
  set u0 := chartLocalMap P hP hc hVh hu epsh ⟨s, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh s.2⟩ with hu0
  refine ⟨(↑hsu.unit⁻¹ : localizedCompletion P.chart epsh) • localizedDerivation (RingHom.ker epsh) Y, ?_⟩

  have hRcase : ∀ (z : P.chart.R) (h : θ z ∈ chartLocalRingAtSlicePrime P hP hc hVh hu epsh),
      ((↑hsu.unit⁻¹ : localizedCompletion P.chart epsh) • localizedDerivation (RingHom.ker epsh) Y) (chartLocalMap P hP hc hVh hu epsh ⟨z, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh z.2⟩) =
        chartLocalMap P hP hc hVh hu epsh ⟨θ z, h⟩ := by
    intro z h
    have hsz : (s : E) * θ z ∈ P.chart.R := hR z z.2
    have h1 : (⟨(s : E) * θ z, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh hsz⟩ : chartLocalRingAtSlicePrime P hP hc hVh hu epsh) =
        ⟨s, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh s.2⟩ * ⟨θ z, h⟩ := Subtype.ext rfl
    have h2 := congrArg (chartLocalMap P hP hc hVh hu epsh) h1
    rw [map_mul] at h2
    have h3 : chartLocalMap P hP hc hVh hu epsh ⟨(s : E) * θ z, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh hsz⟩ =
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (W (cmp z))) := by
      have e := chartLocalMap_of P hP hc hVh hu epsh ⟨(s : E) * θ z, hsz⟩
      rw [e]
      congr 2
      have h0 : ((s : E) • θ) z ∈ P.chart.R := hA z z.2
      rw [hW z h0]
      rfl
    rw [Derivation.smul_apply, smul_eq_mul, chartLocalMap_of]
    have e1 : localizedDerivation (RingHom.ker epsh) Y (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z))) =
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (Y (completionFlow Vh uth (cmp z))) := localizedDerivation_algebraMap _ Y _
    rw [e1, hY, ← h3, h2, ← hu0, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  intro t ht
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff P.chart.R _ hq t).1 ht
  have hb0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_prime P.chart.R _ hq hb
  have haT := hRcase a (hθT _ (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh a.2))
  have hbT := hRcase b (hθT _ (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh b.2))
  have hatb : (a : E) = t * b := by rw [hab, div_mul_cancel₀ _ hb0]
  have e1 : (⟨t, ht⟩ : chartLocalRingAtSlicePrime P hP hc hVh hu epsh) * ⟨b, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh b.2⟩ =
      ⟨a, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh a.2⟩ := Subtype.ext (by
    show t * (b : E) = a
    exact hatb.symm)
  have e2 : (⟨θ (a : E), hθT _ (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh a.2)⟩ : chartLocalRingAtSlicePrime P hP hc hVh hu epsh) =
      ⟨t, ht⟩ * ⟨θ b, hθT _ (chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh b.2)⟩ +
        ⟨b, chart_le_chartLocalRingAtSlicePrime P hP hc hVh hu epsh b.2⟩ * ⟨θ t, hθT t ht⟩ := Subtype.ext (by
    show θ (a : E) = t * θ b + b * θ t
    rw [hatb, Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  have h1 := congrArg ((↑hsu.unit⁻¹ : localizedCompletion P.chart epsh) • localizedDerivation (RingHom.ker epsh) Y)
    (congrArg (chartLocalMap P hP hc hVh hu epsh) e1)
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hbT, haT, e2, map_add, map_mul, map_mul] at h1
  have hbu := isUnit_chartLocalMap P hP hc hVh hu epsh hb
  exact hbu.mul_left_cancel (add_left_cancel h1)

end Foliation.AllRanks.Local.Slicing
