import Desingularization.SemistableReduction.LogChartAlgebra.HeightOneLocalization
import Desingularization.SemistableReduction.LogChartAlgebra.NormalIntersectionHeightOne
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses IsLocalRing
universe u

namespace ValuativeCriterion
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_iff_forall_dvr_mem {R : Subalgebra k K} {x : K} (hR : IsPoint R) :
    x ∈ R ↔ ∀ ξ ∈ Desingularization.LogRegularModels.spec R, IsDiscreteValuationRing ξ → x ∈ ξ := by
  refine ⟨fun hx ξ hξ _ => Localizations.le_of_mem_spec hξ hx, fun h => ?_⟩
  obtain ⟨-, -, -, hN, hF, hIC, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hR
  obtain ⟨a, ha⟩ := LogCharts.normalEqInfLocalizationsHeightOne R K x fun P hP h1 => by
    have h0 : P ≠ ⊥ := by
      rintro rfl; rw [Ideal.height_bot] at h1; exact zero_ne_one h1
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hP).1 (h (Desingularization.LogRegularModels.localizationAt R P) ⟨P, hP, rfl⟩ (isDiscreteValuationRing_localization_of_height_le_one hR P h1.le h0))
    exact ⟨a, b, hb, by rw [e]; exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)⟩
  rw [ha]; exact a.2

theorem finite_setOf_dvr_not_isUnit {A : Subalgebra k K} {f : K} (hA : IsNoetherianRing A) (hf : f ∈ A) (hf0 : f ≠ 0) :
    {ξ | ξ ∈ Desingularization.LogRegularModels.spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ f}.Finite := by
  obtain ⟨f', rfl⟩ : ∃ f' : A, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  refine (((Ideal.span {f'}).finite_minimalPrimes_of_isNoetherianRing A).image (Desingularization.LogRegularModels.localizationAt A)).subset ?_
  rintro ξ ⟨⟨P, hP, rfl⟩, hD, hu⟩
  refine ⟨P, ?_, rfl⟩
  refine ⟨⟨hP, ?_⟩, fun Q hQ hQP => ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact (Localizations.mem_iff_not_isUnitIn_localizationAt hP _).2 hu
  · intro a ha
    obtain ⟨n, y, hy⟩ := exists_dvd_pow_of_ne_zero_of_not_isUnit (D := Desingularization.LogRegularModels.localizationAt A P) (x := toLocalization A P f') (y := toLocalization A P a)
      (fun e => hf0 (congrArg Subtype.val e)) (toLocalization_not_isUnit_of_mem hP ha)
    have hy' : (a : K) ^ n = f' * (y : K) := congrArg Subtype.val hy
    obtain ⟨r, s, hs, e⟩ := (mem_localizationAt_iff hP).1 y.2
    have hsQ : s ∉ Q := fun h => hs (hQP h)
    have key : s * a ^ n = f' * r := Subtype.ext (by
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_mul, hy', e]
      field_simp [coe_ne_zero_of_not_mem hs])
    have hfQ : f' ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
    have hmem : s * a ^ n ∈ Q := key ▸ Q.mul_mem_right r hfQ
    exact hQ.1.mem_of_pow_mem n ((hQ.1.mem_or_mem hmem).resolve_left hsQ)

theorem isDiscreteValuationRing_iff_minimal_not_isUnit {R ξ : Subalgebra k K} {f : K} (hR : IsPoint R) (hf : f ∈ R) (hf0 : f ≠ 0)
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hu : ¬ Desingularization.LogRegularModels.IsUnitIn ξ f) :
    IsDiscreteValuationRing ξ ↔ ∀ ξ' ∈ Desingularization.LogRegularModels.spec ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ' f → ξ' = ξ := by
  obtain ⟨P, hP, rfl⟩ := hξ
  obtain ⟨f', rfl⟩ : ∃ f' : R, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  constructor
  · rintro hD ξ' ⟨q, hq, rfl⟩ hu'
    have hfq : toLocalization R P f' ∈ q := (Localizations.mem_iff_not_isUnitIn_localizationAt hq _).2 hu'
    have hq0 : q ≠ ⊥ := fun e => hf0 (by rw [e, Ideal.mem_bot] at hfq; exact congrArg Subtype.val hfq)
    have hqm : q = maximalIdeal _ :=
      eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance q hq0 hq)
    subst hqm
    exact localization_maximalIdeal_eq_self
  · intro h
    have hfP : f' ∈ P := (Localizations.mem_iff_not_isUnitIn_localizationAt hP _).2 hu
    have hmin : P ∈ (Ideal.span {f'}).minimalPrimes := by
      refine ⟨⟨hP, by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfP⟩, fun Q hQ hQP => ?_⟩
      have hspec : Desingularization.LogRegularModels.localizationAt R Q ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.localizationAt R P) :=
        Localizations.mem_spec_of_le_of_le ⟨Q, hQ.1, rfl⟩ (le_localizationAt R P) (localization_le_localization_of_le hQ.1 hQP)
      have hfQ : f' ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
      have e := h _ hspec ((Localizations.mem_iff_not_isUnitIn_localizationAt hQ.1 _).1 hfQ)
      intro a ha
      have h1 := (Localizations.mem_iff_not_isUnitIn_localizationAt hP a).1 ha
      rw [← e] at h1
      exact (Localizations.mem_iff_not_isUnitIn_localizationAt hQ.1 a).2 h1
    obtain ⟨-, -, -, hN, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hR
    exact isDiscreteValuationRing_localization_of_height_le_one hR P (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hmin)
      (fun e => hf0 (by rw [e, Ideal.mem_bot] at hfP; exact congrArg Subtype.val hfP))

theorem exists_dvr_mem_spec_not_isUnit {R : Subalgebra k K} {f : K} (hR : IsPoint R) (hf : f ∈ Desingularization.LogRegularModels.nonUnits R) (hf0 : f ≠ 0) :
    ∃ ξ ∈ Desingularization.LogRegularModels.spec R, IsDiscreteValuationRing ξ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ f := by
  obtain ⟨-, -, -, hN, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hR
  obtain ⟨f', rfl⟩ : ∃ f' : R, (f' : K) = f := ⟨⟨f, hf.1⟩, rfl⟩
  have hne : Ideal.span {f'} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact fun h => hf.2 ((Localizations.isUnitIn_coe_iff_isUnit f').2 h)
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hPp := hP.isPrime
  have hfP : f' ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f')
  exact ⟨Desingularization.LogRegularModels.localizationAt R P, ⟨P, hPp, rfl⟩,
    isDiscreteValuationRing_localization_of_height_le_one hR P (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
      (fun e => hf0 (by rw [e, Ideal.mem_bot] at hfP; exact congrArg Subtype.val hfP)),
    (Localizations.mem_iff_not_isUnitIn_localizationAt hPp f').1 hfP⟩

theorem isValuationSubalgebra_of_isDiscreteValuationRing {ξ : Subalgebra k K} (hF : SpansFractionField ξ) (hD : IsDiscreteValuationRing ξ) : IsValuationSubalgebra ξ := by
  have hV : ValuationRing ξ :=
    ((IsDiscreteValuationRing.TFAE ξ (IsDiscreteValuationRing.not_isField ξ)).out 1 2).1 hD
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨a, ha⟩ : ξ) ⟨b, hb⟩
  · right
    have hc' : a * (c : K) = b := congrArg Subtype.val hc
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hc'; exact hb0 hc'.symm
    rw [inv_div, ← hc', mul_div_cancel_left₀ _ ha0]; exact c.2
  · left
    have hc' : b * (c : K) = a := congrArg Subtype.val hc
    rw [← hc', mul_div_cancel_left₀ _ hb0]; exact c.2

end ValuativeCriterion

theorem krullProperty_of_subalgebraSpectrumProperties (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) : KrullProperty k where
  mem := fun hR => ValuativeCriterion.mem_iff_forall_dvr_mem hR
  fin := fun hA hf hf0 => ValuativeCriterion.finite_setOf_dvr_not_isUnit hA hf hf0
  minimal := fun hR hf hf0 hξ hu => ValuativeCriterion.isDiscreteValuationRing_iff_minimal_not_isUnit hR hf hf0 hξ hu
  ex := fun hR hf hf0 => ValuativeCriterion.exists_dvr_mem_spec_not_isUnit hR hf hf0
  val := fun hF hD => ValuativeCriterion.isValuationSubalgebra_of_isDiscreteValuationRing hF hD

end Desingularization.SemistableReduction.BirationalAlgebra
