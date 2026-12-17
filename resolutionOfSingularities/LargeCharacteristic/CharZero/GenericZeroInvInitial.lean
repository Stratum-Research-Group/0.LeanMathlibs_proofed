import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.CharZero.ReductionLemma
import LargeCharacteristic.CharZero.MonicSystemUnique

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

open LargeCharacteristic.MonicSystem

variable {N : ℕ} {σ ι : Type*} [Fintype σ]

private theorem genericZeroInvInitial_bijective {n : ℕ} {k : Type*} [Field k] [CharZero k] [IsSepClosed k]
    (C : Centre (Fin n) (LaurentSeries k)) :
    Function.Bijective (algebraMap (LaurentSeries (scalingSetting 0 k C).k) (scalingSetting 0 k C).K') :=
  Function.bijective_id

private theorem genericZeroInvInitial_le_fin {n : ℕ} {k : Type*} [Field k] [CharZero k]
    (F : MonicSystem (MvPowerSeries (Fin n) k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hn : n ≤ N) (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hrat : ∀ s, ∃ q : ℚ, w s = q) (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g ≤ F.inv g := by
  have := hk.isSepClosed
  obtain ⟨M, d, hM, hd⟩ := scaling_exists_common_denom w hw hrat
  refine le_iInf₂ fun c v => le_iInf fun h => ?_
  have hred := scaling_lift_red (p := 0) F (scalingCentre d v) w hw d M hM hd hadm
  have hadmG := scaling_transport_admissible (p := 0) F w hw d M hM hd hadm h
  rcases CharZero.reduction_alternative g hg hn (scalingSetting 0 k (scalingCentre d v))
      (genericZeroInvInitial_bijective (scalingCentre d v)) rfl (scalingLift F d M)
      hred.2 _ hadmG with hI | ⟨Xc, -, -, -, ĉ, -, -, ⟨V, -, hVw, hVadm⟩, -⟩
  · rw [hred.1] at hI
    exact hI.le
  · rw [hred.1] at hVadm
    have := inv_le _ g hVadm
    rw [hVw] at this
    exact this

private theorem genericZeroInvInitial_map_standard_eq {k : Type*} [Field k] {Ω : Type*} [Field Ω]
    (j : k →+* Ω) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (v' : Centre σ Ω)
    (hY : v'.Y = fun s => MvPowerSeries.map j ((Centre.standard (k := k) w hw).Y s))
    (hw' : v'.w = (Centre.standard (k := k) w hw).w) : v' = Centre.standard w hw := by
  obtain ⟨Y, w', hP, hn⟩ := v'
  simp only [Centre.standard] at hY hw'
  subst hY hw'
  simp [Centre.standard, MvPowerSeries.map_X]

theorem genericZeroInvInitial_le_saturated {k : Type*} [Field k] [CharZero k]
    (F : MonicSystem (MvPowerSeries σ k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hrat : ∀ s, ∃ q : ℚ, w s = q) (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g ≤ F.inv g := by
  set e := Fintype.equivFin σ
  rw [← scaling_inv_map_ringEquiv g (F.initialSystem w) (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    ← scaling_inv_map_ringEquiv g F (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    scaling_initialSystem_map_rename]
  exact genericZeroInvInitial_le_fin _ hk g hg hσ (w ∘ e.symm) (fun s => hw _)
    (fun s => hrat _) (scaling_admissible_rename F e w hw hadm)

theorem genericZeroInvInitial_inv_initialSystem_le {k : Type u} [Field k] [CharZero k]
    (F : MonicSystem (MvPowerSeries σ k) ι) [NeZero N] [Finite ι]
    (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hrat : ∀ s, ∃ q : ℚ, w s = q) (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g ≤ F.inv g := by
  obtain ⟨Ω, _, _, ⟨j⟩, hΩ⟩ := CharZero.exists_isSaturatedField k
  obtain ⟨v', hY, hw', -, hadm'⟩ := F.transport_admissible_map j hadm
  rw [genericZeroInvInitial_map_standard_eq j w hw v' hY hw'] at hadm'
  have hc : (fun i => MvPowerSeries.map j ((0 : ι → MvPowerSeries σ k) i)) = 0 := by
    funext i
    simp
  rw [hc] at hadm'
  have h₁ := LargeCharacteristic.CharZero.MonicSystem.inv_map_of_ringHom (F.initialSystem w) g hg hσ j
  rw [transport_initialSystem_map] at h₁
  rw [← h₁, ← LargeCharacteristic.CharZero.MonicSystem.inv_map_of_ringHom F g hg hσ j]
  exact genericZeroInvInitial_le_saturated (F.map (MvPowerSeries.map (σ := σ) j)) hΩ g hg hσ w hw hrat hadm'

end LargeCharacteristic.CharZero

end
