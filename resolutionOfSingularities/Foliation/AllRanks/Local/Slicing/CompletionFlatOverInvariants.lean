import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Local.Slicing.CompletionFromTruncations
import Foliation.AllRanks.Local.Slicing.AdjointDerivationLemmas
import Foliation.AllRanks.Local.Slicing.SlicePrimeIdeals
import Foliation.AllRanks.Local.IndEtale.AdicCompletenessGradedNormality
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Polynomial

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (hu : IsCompletionImage P.chart cmp P.sliceElement uth)

noncomputable def polynomialEvalSliceCoord (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart) :
    Polynomial (P.flowInvariants Vh) →+* ChartCompletion P.chart :=
  Polynomial.eval₂RingHom (algebraMap (P.flowInvariants Vh) (ChartCompletion P.chart)) uth

theorem polynomialEvalSliceCoord_apply (p : Polynomial (P.flowInvariants Vh)) : polynomialEvalSliceCoord P Vh uth p = p.eval₂ (algebraMap (P.flowInvariants Vh) (ChartCompletion P.chart)) uth :=
  rfl

theorem map_span_X_polynomialEvalSliceCoord : (Ideal.span {(X : Polynomial (P.flowInvariants Vh))}).map (polynomialEvalSliceCoord P Vh uth) = Ideal.span {uth} := by
  rw [Ideal.map_span, Set.image_singleton, polynomialEvalSliceCoord_apply, Polynomial.eval₂_X]

include hP hc hVh hu in
theorem completedSliceCoord_ne_zero : uth ≠ 0 := by
  intro h0
  have h1 := (completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu).2.2.2.2.2.2.2.2
  rw [h0, _root_.map_zero] at h1
  exact zero_ne_one h1

include hP hc hVh hu in
theorem span_completedSliceCoord_ne_top : Ideal.span {uth} ≠ ⊤ := by
  intro h
  have h1 : (1 : ChartCompletion P.chart) ∈ Ideal.span {uth} := h ▸ Submodule.mem_top
  have := ((completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu).2.2.2.2.2.1 1).2 h1
  rw [(completionFlow_respects_ring_structure P hP hc hVh hu).2.2.1] at this
  exact one_ne_zero this

include hP hc hVh hu in
theorem isAdicComplete_completedSliceCoord : IsAdicComplete (Ideal.span {uth}) (ChartCompletion P.chart) := by
  haveI : IsAdicComplete (maximalIdeal (ChartCompletion P.chart)) (ChartCompletion P.chart) := by
    rw [Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X]; infer_instance
  exact IndEtale.completeLocalRingAdicComplete (ChartCompletion P.chart) _ (span_completedSliceCoord_ne_top P hP hc hVh hu)

include hP hc hVh hu in

theorem eq_zero_of_sum_mul_completedSliceCoord_pow_mem : ∀ (m : ℕ) (a : ℕ → ChartCompletion P.chart), (∀ j, Vh (a j) = 0) →
    (∑ j ∈ Finset.range m, a j * uth ^ j) ∈ Ideal.span {uth} ^ m → ∀ j < m, a j = 0 := by
  intro m
  induction m with
  | zero => intro a _ _ j hj; omega
  | succ m ih =>
    intro a ha hs j hj
    obtain ⟨-, -, -, -, hid, hker, -, -, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
    set Φh := phiLRingHom P hP hc hVh hu
    have hΦ : ∀ f, Φh f = completionFlow Vh uth f := fun f => rfl
    have hu0 : Φh uth = 0 := by rw [hΦ]; exact (hker uth).2 (Ideal.mem_span_singleton_self uth)
    have hsplit : ∑ j ∈ Finset.range (m + 1), a j * uth ^ j =
        a 0 + uth * ∑ j ∈ Finset.range m, a (j + 1) * uth ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hmem1 : ∑ j ∈ Finset.range (m + 1), a j * uth ^ j ∈ Ideal.span {uth} :=
      Ideal.pow_le_self (Nat.succ_ne_zero m) hs
    have ha0 : a 0 = 0 := by
      have h1 : Φh (∑ j ∈ Finset.range (m + 1), a j * uth ^ j) = 0 := by rw [hΦ]; exact (hker _).2 hmem1
      rw [hsplit, _root_.map_add, _root_.map_mul, hu0, zero_mul, add_zero, hΦ, hid _ (ha 0)] at h1
      exact h1
    rcases j with _ | j
    · exact ha0
    · have hT : ∑ j ∈ Finset.range m, a (j + 1) * uth ^ j ∈ Ideal.span {uth} ^ m := by
        rw [hsplit, ha0, zero_add, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        obtain ⟨c, hc'⟩ := hs
        refine ⟨c, ?_⟩
        have hne := completedSliceCoord_ne_zero P hP hc hVh hu
        apply mul_left_cancel₀ hne
        rw [hc', pow_succ]
        ring
      exact ih (fun j => a (j + 1)) (fun j => ha (j + 1)) hT j (by omega)

include hP hc hVh hu in
theorem transversalDerivation_C_inv_factorial_eq_zero (m : ℕ) : Vh (MvPowerSeries.C ((m.factorial : P.chart.κ))⁻¹) = 0 := by
  have hc0 : ((m.factorial : P.chart.κ)) ≠ 0 := by
    have : CharZero P.chart.κ := charZero_of_injective_algebraMap (algebraMap k P.chart.κ).injective
    exact_mod_cast Nat.factorial_ne_zero m
  have h1 : MvPowerSeries.C ((m.factorial : P.chart.κ))⁻¹ * (m.factorial : ChartCompletion P.chart) = 1 := by
    rw [← _root_.map_natCast (MvPowerSeries.C (σ := ChartVars P.chart) (R := P.chart.κ)), ← _root_.map_mul, inv_mul_cancel₀ hc0, _root_.map_one]
  have h2 := congrArg Vh h1
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, Derivation.map_one_eq_zero, smul_eq_mul] at h2
  have hne : (m.factorial : ChartCompletion P.chart) ≠ 0 := by
    rw [← _root_.map_natCast (MvPowerSeries.C (σ := ChartVars P.chart) (R := P.chart.κ))]
    exact fun h => hc0 ((MvPowerSeries.C_injective (σ := ChartVars P.chart) (R := P.chart.κ)) (by rw [h, _root_.map_zero]))
  exact (mul_eq_zero.1 h2).resolve_left hne

include hP hc hVh hu in
theorem truncationMap_polynomialEvalSliceCoord_bijective (m : ℕ) :
    Function.Bijective (truncationMap (polynomialEvalSliceCoord P Vh uth) (Ideal.span {(X : Polynomial (P.flowInvariants Vh))}) m) := by
  obtain ⟨-, -, hVΦ, -, -, -, -, htay, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  constructor
  · rw [RingHom.injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [truncationMap_mk, Ideal.Quotient.eq_zero_iff_mem, map_span_X_polynomialEvalSliceCoord] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    set N := max (p.natDegree + 1) m with hN
    have hsum : polynomialEvalSliceCoord P Vh uth p = ∑ i ∈ Finset.range N, ((p.coeff i : P.flowInvariants Vh) : ChartCompletion P.chart) * uth ^ i := by
      rw [polynomialEvalSliceCoord_apply, Polynomial.eval₂_eq_sum_range' (n := N) _ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
      rfl
    have hlow : (∑ i ∈ Finset.range m, ((p.coeff i : P.flowInvariants Vh) : ChartCompletion P.chart) * uth ^ i) ∈ Ideal.span {uth} ^ m := by
      have hhigh : (∑ i ∈ Finset.Ico m N, ((p.coeff i : P.flowInvariants Vh) : ChartCompletion P.chart) * uth ^ i) ∈ Ideal.span {uth} ^ m := by
        refine Ideal.sum_mem _ fun i hi => ?_
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hmi : m ≤ i := (Finset.mem_Ico.1 hi).1
        exact Dvd.dvd.mul_left (pow_dvd_pow uth hmi) _
      have htot := hsum ▸ hx
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_right _ _ : m ≤ N)] at htot
      have := Ideal.sub_mem _ htot hhigh
      rwa [add_sub_cancel_right] at this
    have := eq_zero_of_sum_mul_completedSliceCoord_pow_mem P hP hc hVh hu m (fun i => ((p.coeff i : P.flowInvariants Vh) : ChartCompletion P.chart)) (fun i => (p.coeff i).2) hlow d hd
    exact Subtype.ext this
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : ∀ j, MvPowerSeries.C ((j.factorial : P.chart.κ))⁻¹ * completionFlow Vh uth ((⇑Vh)^[j] f) ∈ P.flowInvariants Vh := fun j => by
      show Vh _ = 0
      rw [Derivation.leibniz, hVΦ, transversalDerivation_C_inv_factorial_eq_zero P hP hc hVh hu j, smul_zero, smul_zero, add_zero]
    refine ⟨Ideal.Quotient.mk _ (∑ j ∈ Finset.range m, Polynomial.monomial j ⟨_, hmem j⟩), ?_⟩
    rw [truncationMap_mk, map_span_X_polynomialEvalSliceCoord, Ideal.Quotient.eq]
    have h1 := htay f m
    have h2 : polynomialEvalSliceCoord P Vh uth (∑ j ∈ Finset.range m, Polynomial.monomial j (⟨_, hmem j⟩ : P.flowInvariants Vh)) =
        ∑ j ∈ Finset.range m, MvPowerSeries.C ((j.factorial : P.chart.κ))⁻¹ * completionFlow Vh uth ((⇑Vh)^[j] f) * uth ^ j := by
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [polynomialEvalSliceCoord_apply, Polynomial.eval₂_monomial]
      rfl
    rw [h2, ← neg_sub, Ideal.neg_mem_iff]
    exact h1

include hP hc hVh hu in

theorem isNoetherianRing_flowInvariants : IsNoetherianRing (P.flowInvariants Vh) := by
  obtain ⟨-, -, hVΦ, -, hid, -, -, -, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  let f : ChartCompletion P.chart →+* P.flowInvariants Vh := (phiLRingHom P hP hc hVh hu).codRestrict (P.flowInvariants Vh) (fun x => hVΦ x)
  refine isNoetherianRing_of_surjective (ChartCompletion P.chart) (P.flowInvariants Vh) f fun s => ⟨(s : ChartCompletion P.chart), Subtype.ext ?_⟩
  exact hid _ s.2

include hP hc hVh hu in

theorem flat_over_flowInvariants : Module.Flat (P.flowInvariants Vh) (ChartCompletion P.chart) := by
  haveI := isNoetherianRing_flowInvariants P hP hc hVh hu
  haveI := isAdicComplete_completedSliceCoord P hP hc hVh hu
  haveI : IsAdicComplete ((Ideal.span {(X : Polynomial (P.flowInvariants Vh))}).map (polynomialEvalSliceCoord P Vh uth)) (ChartCompletion P.chart) := by
    rw [map_span_X_polynomialEvalSliceCoord]; infer_instance
  have hflat := flat_of_truncations_bijective (polynomialEvalSliceCoord P Vh uth) (Ideal.span {X}) (truncationMap_polynomialEvalSliceCoord_bijective P hP hc hVh hu)
  letI : Algebra (Polynomial (P.flowInvariants Vh)) (ChartCompletion P.chart) := (polynomialEvalSliceCoord P Vh uth).toAlgebra
  haveI : Module.Flat (Polynomial (P.flowInvariants Vh)) (ChartCompletion P.chart) := hflat
  haveI : IsScalarTower (P.flowInvariants Vh) (Polynomial (P.flowInvariants Vh)) (ChartCompletion P.chart) :=
    IsScalarTower.of_algebraMap_eq fun s => by
      rw [RingHom.algebraMap_toAlgebra, Polynomial.algebraMap_apply, polynomialEvalSliceCoord_apply, Polynomial.eval₂_C]
      rfl
  exact Module.Flat.trans (P.flowInvariants Vh) (Polynomial (P.flowInvariants Vh)) (ChartCompletion P.chart)

end Foliation.AllRanks.Local.Slicing
