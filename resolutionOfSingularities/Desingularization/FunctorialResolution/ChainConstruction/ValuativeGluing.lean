import Desingularization.FunctorialResolution.ChainConstruction.ValuativeChartConditions
import Desingularization.FunctorialResolution.EquivariantChartValuations.RegularValues
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NormsOfPowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

def centerIdeal {k R : Type u} [Field k] [CommRing R] [Algebra k R] {κ : Type u} [Field κ] [Algebra k κ]
    (η : R →ₐ[k] HahnRing κ) : Ideal R where
  carrier := {a | hahnNorm (η a) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact (hahnNorm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp [hahnNorm_zero]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, hahnNorm_mul] at *
    exact (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans_lt hx

lemma centerIdeal_isPrime {k R : Type u} [Field k] [CommRing R] [Algebra k R] {κ : Type u} [Field κ] [Algebra k κ]
    (η : R →ₐ[k] HahnRing κ) : (centerIdeal η).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    intro h
    have h' : hahnNorm (η 1) < 1 := h
    rw [map_one, hahnNorm_one] at h'
    exact lt_irrefl _ h'
  · intro a b hab
    have h' : hahnNorm (η (a * b)) < 1 := hab
    rw [map_mul, hahnNorm_mul] at h'
    by_contra hne
    rw [not_or] at hne
    have ha : ¬ hahnNorm (η a) < 1 := hne.1
    have hb : ¬ hahnNorm (η b) < 1 := hne.2
    have ha1 : hahnNorm (η a) = 1 := le_antisymm (hahnNorm_le_one _) (not_lt.mp ha)
    have hb1 : hahnNorm (η b) = 1 := le_antisymm (hahnNorm_le_one _) (not_lt.mp hb)
    rw [ha1, hb1, one_mul] at h'
    exact lt_irrefl _ h'

theorem valuativeGluing_of_ingredients (h1 : ValuationIdealIsIntegralClosureOnCharts.{u}) (h2 : NormalizedBlowupRegularOverIntegralClosure.{u}) (h3 : NormalizedBlowupRegularOverIsLocal.{u}) : ValuationBoundGluing.{u} := by
  intro k R _ _ _ t Bd huniq hcharts
  have hbound : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (η : R →ₐ[k] HahnRing κ),
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 →
        ∃ r, Bd κ η r ∧ setNorm η (boundedValuationSet t Bd) = r := by
    intro κ _ _ hκ η ht0 ht1
    obtain ⟨A₁, _, _, t₁, JS, N, v, v₁, Φ, hv, hc⟩ := hcharts (centerIdeal η) (centerIdeal_isPrime η) ht1
    have hc' := hc
    obtain ⟨-, -, -, -, hk, -, -, -, hB⟩ := hc'
    have hu : IsUnit ((η : R →+* HahnRing κ) v) := by
      rw [isUnit_iff_hahnNorm_eq_one]
      exact le_antisymm (hahnNorm_le_one _) (not_lt.mp hv)
    let ψ : Localization.Away v →+* HahnRing κ := IsLocalization.Away.lift v hu
    have hψ : ∀ x : R, ψ (algebraMap R (Localization.Away v) x) = η x := fun x =>
      IsLocalization.Away.lift_eq v hu x
    let η₁ : A₁ →ₐ[k] HahnRing κ :=
      { toRingHom := ψ.comp (Φ.symm.toRingHom.comp (algebraMap A₁ (Localization.Away v₁)))
        commutes' := fun c => by
          change ψ (Φ.symm (algebraMap A₁ (Localization.Away v₁) (algebraMap k A₁ c))) = _
          rw [← hk c, RingEquiv.symm_apply_apply, hψ, AlgHom.commutes] }
    obtain ⟨r, hBr, hr⟩ := hB κ hκ η η₁ hu (fun a => rfl) ht0 ht1
    refine ⟨r, hBr, ?_⟩
    have hr0 : 0 ≤ r := by
      rw [← hr]
      unfold setNorm
      apply Real.sSup_nonneg
      rintro _ ⟨a, -, rfl⟩
      exact hahnNorm_nonneg _
    have hS : ∀ b ∈ boundedValuationSet t Bd, hahnNorm (η b) ≤ r := by
      intro b hb
      unfold boundedValuationSet at hb
      exact hb κ hκ η ht0 ht1 r hBr
    apply le_antisymm
    · unfold setNorm
      apply Real.sSup_le _ hr0
      rintro _ ⟨b, hb, rfl⟩
      exact hS b hb
    · set M := setNorm η (boundedValuationSet t Bd) with hMdef
      have hM0 : 0 ≤ M := by
        rw [hMdef]
        unfold setNorm
        apply Real.sSup_nonneg
        rintro _ ⟨a, -, rfl⟩
        exact hahnNorm_nonneg _
      have hSM : ∀ b ∈ boundedValuationSet t Bd, hahnNorm (η b) ≤ M := by
        intro b hb
        rw [hMdef]
        unfold setNorm
        refine le_csSup ⟨1, ?_⟩ ⟨b, hb, rfl⟩
        rintro _ ⟨a, -, rfl⟩
        exact hahnNorm_le_one _
      have hmap : Ideal.map (algebraMap R (Localization.Away v)) (Ideal.span (boundedValuationSet t Bd))
          ≤ normBallIdeal ψ M hM0 := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        intro b hb
        show hahnNorm (ψ (algebraMap R (Localization.Away v) b)) ≤ M
        rw [hψ]
        exact hSM b hb
      have hJ : ∀ j ∈ JS, hahnNorm (η₁ j) ≤ M := by
        intro j hj
        have h1j : algebraMap A₁ (Localization.Away v₁) j ∈
            Ideal.map (Φ : Localization.Away v →+* Localization.Away v₁) (Ideal.map (algebraMap R (Localization.Away v)) (Ideal.span (boundedValuationSet t Bd))) := by
          rw [h1 k R t Bd huniq hcharts A₁ t₁ JS N v v₁ Φ hc]
          apply Ideal.subset_span
          apply mem_integralClosureIdeal_of_mem
          exact Ideal.mem_map_of_mem _ hj
        rw [Ideal.map_comap_of_equiv, Ideal.mem_comap] at h1j
        exact hmap h1j
      rw [← hr]
      unfold setNorm
      apply Real.sSup_le _ hM0
      rintro _ ⟨j, hj, rfl⟩
      exact hJ j hj
  refine ⟨?_, hbound⟩
  apply h3 R t (Ideal.span (boundedValuationSet t Bd))
  intro 𝔭 h𝔭 ht
  obtain ⟨A₁, _, _, t₁, JS, N, v, v₁, Φ, hv, hc⟩ := hcharts 𝔭 h𝔭 ht
  have hc' := hc
  obtain ⟨hN, hIC, -, ht₁, -, hΦt, hpow, hreg, -⟩ := hc'
  refine ⟨A₁, inferInstance, t₁, v, v₁, Φ, _, hv, hΦt, rfl, ?_⟩
  rw [h1 k R t Bd huniq hcharts A₁ t₁ JS N v v₁ Φ hc]
  exact h2 A₁ t₁ JS N v₁ hN hIC ht₁ hpow hreg

end Desingularization.FunctorialResolution.ChainConstruction
