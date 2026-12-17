import Desingularization.FunctorialResolution.ChainConstruction.ChartPoints
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {t : R}
  {Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop}

lemma exists_pow_height_le_bound_on_chart (huniq : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r r', Bd κ η r → Bd κ η r' → r = r')
    {A₂ : Type u} [CommRing A₂] [Algebra k A₂] {t₂ : A₂} {JS₂ : Ideal A₂} {N₂ : ℕ} {u₂ : R} {v₂ : A₂}
    {Ψ : Localization.Away u₂ ≃+* Localization.Away v₂} (hC₂ : IsValuativeChart t Bd t₂ JS₂ N₂ u₂ v₂ Ψ) (u w : R)
    (hw : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      IsUnit ((η : R →+* HahnRing κ) u) → 0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r, Bd κ η r → hahnNorm (η w) ≤ r) :
    ∃ M : ℕ, ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      IsUnit ((η : R →+* HahnRing κ) u₂) → 0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r, Bd κ η r → hahnNorm (η (u ^ M * w)) ≤ r := by
  classical
  have hC := hC₂
  unfold IsValuativeChart at hC
  obtain ⟨hN₂, -, hFT₂, ht₂, -, hΨt, hJS₂, -, -⟩ := hC
  
  let s : Localization.Away v₂ := Ψ (algebraMap R (Localization.Away u₂) u)
  let b : Localization.Away v₂ := Ψ (algebraMap R (Localization.Away u₂) w)
  let T' : Localization.Away s := algebraMap _ (Localization.Away s) (algebraMap A₂ (Localization.Away v₂) t₂)
  let I : Ideal (Localization.Away v₂) := JS₂.map (algebraMap A₂ (Localization.Away v₂))
  let bb : Ideal (Localization.Away s) := I.map (algebraMap _ (Localization.Away s))
  have hNv : IsNoetherianRing (Localization.Away v₂) :=
    IsLocalization.isNoetherianRing (Submonoid.powers v₂) _ hN₂
  have hNs : IsNoetherianRing (Localization.Away s) :=
    IsLocalization.isNoetherianRing (Submonoid.powers s) _ hNv
  have hFTv : Algebra.FiniteType k (Localization.Away v₂) := by
    haveI := IsLocalization.Away.finitePresentation (S := Localization.Away v₂) v₂
    exact Algebra.FiniteType.trans hFT₂ inferInstance
  have hFTs : Algebra.FiniteType k (Localization.Away s) := by
    haveI := IsLocalization.Away.finitePresentation (S := Localization.Away s) s
    exact Algebra.FiniteType.trans hFTv inferInstance
  have hT' : T' ∈ nonZeroDivisors (Localization.Away s) :=
    algebraMap_away_mem_nonZeroDivisors s (algebraMap_away_mem_nonZeroDivisors v₂ ht₂)
  have hTbb : ∃ m : ℕ, T' ^ m ∈ bb := by
    refine ⟨N₂, ?_⟩
    have h := Ideal.mem_map_of_mem (algebraMap _ (Localization.Away s))
      (Ideal.mem_map_of_mem (algebraMap A₂ (Localization.Away v₂)) hJS₂)
    simpa only [T', map_pow] using h
  
  have key : algebraMap _ (Localization.Away s) b ∈ integralClosureOfIdeal bb := by
    refine subset_integralClosureIdeal_of_norm_le (k := k) T' (Ideal.span {algebraMap _ (Localization.Away s) b}) bb
      hNs hFTs hT' hTbb ?_ (Ideal.subset_span rfl)
    rintro κ _ _ hκ ⟨y, hy0, hy1⟩
    let y' : Localization.Away v₂ →+* HahnRing κ := (y : Localization.Away s →+* HahnRing κ).comp (algebraMap _ _)
    have hy' : ∀ x, y' x = y (algebraMap _ (Localization.Away s) x) := fun _ => rfl
    have hyk : ∀ c : k, y' (algebraMap A₂ (Localization.Away v₂) (algebraMap k A₂ c)) = algebraMap k (HahnRing κ) c := by
      intro c
      rw [hy', ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact y.commutes c
    have hyt : y' (algebraMap A₂ (Localization.Away v₂) t₂) = y T' := rfl
    have h0 : 0 < hahnNorm (y' (algebraMap A₂ (Localization.Away v₂) t₂)) := by
      rw [hyt]; exact height_pos_of_ne_zero hy0
    have h1 : hahnNorm (y' (algebraMap A₂ (Localization.Away v₂) t₂)) < 1 := by
      rw [hyt]; exact hy1
    obtain ⟨η, r, hη, hBd, hr⟩ := exists_point_norm_bound_on_chart hC₂ hκ y' hyk h0 h1
    have hηc : ∀ a : R, (η : R →+* HahnRing κ) a = y' (Ψ (algebraMap R _ a)) := fun a => hη a
    have hηt : η t = y' (algebraMap A₂ (Localization.Away v₂) t₂) := by rw [hη, hΨt]
    have hηu : IsUnit ((η : R →+* HahnRing κ) u) := by
      rw [hηc, hy']
      exact (IsLocalization.Away.algebraMap_isUnit s).map y
    have hηw : hahnNorm (η w) ≤ r :=
      hw κ hκ η hηu (hηt ▸ h0) (hηt ▸ h1) r hBd
    have hηb : η w = y (algebraMap _ (Localization.Away s) b) := by rw [hη, hy']
    have hr_le : r ≤ supNorm (⟨y, hy0, hy1⟩ : HahnArc k κ (Localization.Away s) T') (bb : Set (Localization.Away s)) := by
      rw [hr]
      apply csSup_le (Set.Nonempty.image _ ⟨0, JS₂.zero_mem⟩)
      rintro _ ⟨x, hx, rfl⟩
      exact ValuativeCriterion.hahnNorm_apply_le_supNorm hahnNorm_properties
        (⟨y, hy0, hy1⟩ : HahnArc k κ (Localization.Away s) T') bb
        (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
    apply ValuativeCriterion.supNorm_le
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    refine le_trans ?_ hr_le
    change hahnNorm (y (c * algebraMap _ (Localization.Away s) b)) ≤ r
    rw [map_mul, HahnNorm.hahnNorm_mul, ← hηb]
    calc hahnNorm (y c) * hahnNorm (η w) ≤ 1 * hahnNorm (η w) :=
          mul_le_mul_of_nonneg_right (HahnNorm.hahnNorm_le_one _) (HahnNorm.hahnNorm_nonneg _)
      _ = hahnNorm (η w) := one_mul _
      _ ≤ r := hηw
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_integralClosure_of_away s I b key
  refine ⟨M, ?_⟩
  intro κ _ _ hκ η hu₂ h0 h1 r hr
  have hz : Ψ.symm (s ^ M * b) * algebraMap R (Localization.Away u₂) u₂ ^ 0 =
      algebraMap R (Localization.Away u₂) (u ^ M * w) := by
    simp only [s, b, pow_zero, mul_one, ← map_pow, ← map_mul, RingEquiv.symm_apply_apply]
  exact height_le_bound_of_mem_integralClosure huniq hC₂ hM hz κ hκ η hu₂ h0 h1 r hr

end Desingularization.FunctorialResolution.ChainConstruction
