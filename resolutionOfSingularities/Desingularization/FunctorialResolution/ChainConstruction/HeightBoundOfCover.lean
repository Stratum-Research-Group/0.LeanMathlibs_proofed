import Desingularization.FunctorialResolution.ChainConstruction.GlobalHeightBound
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

private def smallNormIdeal (κ : Type u) [Field κ] : Ideal (HahnRing κ) where
  carrier := {y | hahnNorm y < 1}
  add_mem' := fun ha hb => lt_of_le_of_lt (hahnNorm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by
    show hahnNorm (0 : HahnRing κ) < 1
    rw [hahnNorm_zero]
    exact zero_lt_one
  smul_mem' := fun c x hx => by
    show hahnNorm (c * x) < 1
    rw [hahnNorm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)) hx

private lemma exists_uniform_of_mono {α : Type*} (T : Finset α) (P : α → ℕ → Prop)
    (hmono : ∀ a M M', M ≤ M' → P a M → P a M') (h : ∀ a ∈ T, ∃ M, P a M) : ∃ M, ∀ a ∈ T, P a M := by
  classical
  choose! f hf using h
  exact ⟨T.sup f, fun a ha => hmono a (f a) (T.sup f) (Finset.le_sup ha) (hf a ha)⟩

private lemma pow_mul_bound_mono {k R : Type u} [Field k] [CommRing R] [Algebra k R] {t : R}
    {Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop} {v u w : R} {M M' : ℕ}
    (hMM : M ≤ M')
    (h : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      IsUnit ((η : R →+* HahnRing κ) v) → 0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r, Bd κ η r →
        hahnNorm (η (u ^ M * w)) ≤ r) :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      IsUnit ((η : R →+* HahnRing κ) v) → 0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r, Bd κ η r →
        hahnNorm (η (u ^ M' * w)) ≤ r := by
  intro κ _ _ hκ η hv h0 h1 r hr
  refine le_trans ?_ (h κ hκ η hv h0 h1 r hr)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMM
  rw [pow_add, mul_comm (u ^ M) (u ^ d), mul_assoc, map_mul, hahnNorm_mul]
  exact mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)

lemma exists_pow_height_le_bound_of_cover {k R : Type u} [Field k] [CommRing R] [Algebra k R] {t : R}
    {Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop}
    (huniq : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r r', Bd κ η r → Bd κ η r' → r = r')
    (hcharts : ∀ 𝔭 : Ideal R, 𝔭.IsPrime → t ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
        (Φ : Localization.Away u ≃+* Localization.Away u₁), u ∉ 𝔭 ∧ IsValuativeChart t Bd t₁ JS N u u₁ Φ)
    (u w : R)
    (hw : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      IsUnit ((η : R →+* HahnRing κ) u) → 0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r, Bd κ η r → hahnNorm (η w) ≤ r) :
    ∃ M : ℕ, u ^ M * w ∈ boundedValuationSet t Bd := by
  classical
  let C : Set R := {v | ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u₁ : A₁)
    (Φ : Localization.Away v ≃+* Localization.Away u₁), IsValuativeChart t Bd t₁ JS N v u₁ Φ}
  have htop : Ideal.span (insert t C) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨A₁, i1, i2, t₁, JS, N, v, u₁, Φ, hv, hch⟩ :=
      hcharts 𝔪 h𝔪.isPrime (hle (Ideal.subset_span (Set.mem_insert _ _)))
    exact hv (hle (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨A₁, i1, i2, t₁, JS, N, u₁, Φ, hch⟩)))
  have h1 : (1 : R) ∈ Submodule.span R (insert t C) := by
    have : (1 : R) ∈ Ideal.span (insert t C) := by rw [htop]; exact Submodule.mem_top
    exact this
  obtain ⟨T, hTsub, hT1⟩ := Submodule.mem_span_finite_of_mem_span h1
  have hloc : ∀ v ∈ T, ∃ M : ℕ, v ∈ C → ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ η : R →ₐ[k] HahnRing κ, IsUnit ((η : R →+* HahnRing κ) v) → 0 < hahnNorm (η t) →
        hahnNorm (η t) < 1 → ∀ r, Bd κ η r → hahnNorm (η (u ^ M * w)) ≤ r := by
    intro v _
    by_cases hvC : v ∈ C
    · obtain ⟨A₁, i1, i2, t₁, JS, N, u₁, Φ, hch⟩ := hvC
      obtain ⟨M, hM⟩ := exists_pow_height_le_bound_on_chart huniq hch u w hw
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hvC⟩
  obtain ⟨M, hM⟩ := exists_uniform_of_mono T _
    (fun v M M' hMM hP hvC => pow_mul_bound_mono hMM (hP hvC)) hloc
  refine ⟨M, ?_⟩
  simp only [boundedValuationSet, Set.mem_ofPred_eq]
  intro κ _ _ hκ η h0 h1' r hr
  have hex : ∃ v ∈ T, v ∈ C ∧ IsUnit ((η : R →+* HahnRing κ) v) := by
    by_contra hno
    push Not at hno
    have hle : Ideal.span (↑T : Set R) ≤ Ideal.comap (η : R →+* HahnRing κ) (smallNormIdeal κ) := by
      rw [Ideal.span_le]
      intro v hv
      rw [SetLike.mem_coe, Ideal.mem_comap]
      show hahnNorm ((η : R →+* HahnRing κ) v) < 1
      rcases hTsub hv with hvt | hvC
      · rw [hvt]
        exact h1'
      · have hnu := hno v hv hvC
        rw [isUnit_iff_hahnNorm_eq_one] at hnu
        exact lt_of_le_of_ne (hahnNorm_le_one _) hnu
    have h1m := hle hT1
    rw [Ideal.mem_comap, map_one] at h1m
    have h1lt : hahnNorm (1 : HahnRing κ) < 1 := h1m
    rw [hahnNorm_one] at h1lt
    exact lt_irrefl _ h1lt
  obtain ⟨v, hvT, hvC, hvu⟩ := hex
  exact hM v hvT hvC κ hκ η hvu h0 h1' r hr

theorem valuationIdealIsIntegralClosureOnCharts : ValuationIdealIsIntegralClosureOnCharts.{u} := by
  unfold ValuationIdealIsIntegralClosureOnCharts
  intro k R _ _ _ t Bd huniq hcharts A₁ _ _ t₁ JS N u u₁ Φ hC
  apply le_antisymm
  · rw [Ideal.map_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact Ideal.subset_span (valuationIdeal_map_le_integralClosure hC hf)
  · rw [Ideal.span_le]
    intro z hz
    obtain ⟨⟨w, ⟨_, a, rfl⟩⟩, hws⟩ := IsLocalization.surj (Submonoid.powers u) (Φ.symm z)
    have hws' : Φ.symm z * algebraMap R (Localization.Away u) u ^ a = algebraMap R _ w := by
      rw [← map_pow]
      exact hws
    have hwb := height_le_bound_of_mem_integralClosure huniq hC hz hws'
    obtain ⟨M, hM⟩ := exists_pow_height_le_bound_of_cover huniq hcharts u w hwb
    have hunit : IsUnit (algebraMap R (Localization.Away u) u) := IsLocalization.Away.algebraMap_isUnit u
    obtain ⟨e, he⟩ := hunit.pow (a + M)
    have hkey : Φ.symm z = algebraMap R (Localization.Away u) (u ^ M * w) * ↑e⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, he, map_mul, map_pow, pow_add, ← mul_assoc, hws']
      ring
    have hz' : z = Φ (algebraMap R _ (u ^ M * w)) * Φ ↑e⁻¹ := by
      rw [← map_mul, ← hkey, RingEquiv.apply_symm_apply]
    rw [SetLike.mem_coe, hz']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hM)))

end Desingularization.FunctorialResolution.ChainConstruction
