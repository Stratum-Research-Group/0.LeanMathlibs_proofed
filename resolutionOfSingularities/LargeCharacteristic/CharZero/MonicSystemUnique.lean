import LargeCharacteristic.CharZero.MonicSystemExtendVar
import LargeCharacteristic.CharZero.SaturatedField

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

open LargeCharacteristic.MonicSystem

section Unique

variable {N : ℕ} {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharZero k]
  (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem monicSystemUnique_map_standard_eq {Ω : Type*} [Field Ω] (j : k →+* Ω) (w : σ → ℝ)
    (hw : ∀ s, 0 ≤ w s) (v' : Centre σ Ω)
    (hY : v'.Y = fun s => MvPowerSeries.map j ((Centre.standard (k := k) w hw).Y s))
    (hw' : v'.w = (Centre.standard (k := k) w hw).w) : v' = Centre.standard w hw := by
  obtain ⟨Y, w', hP, hn⟩ := v'
  simp only [Centre.standard] at hY hw'
  subst hY hw'
  simp [Centre.standard, MvPowerSeries.map_X]

variable [Finite ι] [NeZero N] (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N)
include hg hσ

theorem MonicSystem.IsOptimal.pairEquiv {c c' : ι → MvPowerSeries σ k} {v v' : Centre σ k}
    (h : F.IsOptimal g c v) (h' : F.IsOptimal g c' v') : MonicSystem.PairEquiv c v c' v' := by
  obtain ⟨Ω, _, _, ⟨j⟩, hΩ⟩ := CharZero.exists_isSaturatedField k
  obtain ⟨V₁, -, -, hI₁, o₁⟩ := LargeCharacteristic.CharZero.MonicSystem.IsOptimal.map_of_ringHom F g hg hσ j h
  obtain ⟨V₂, -, -, hI₂, o₂⟩ := LargeCharacteristic.CharZero.MonicSystem.IsOptimal.map_of_ringHom F g hg hσ j h'
  have hu := LargeCharacteristic.CharZero.MonicSystem.scaling_isOptimal_unique (F.map (MvPowerSeries.map (σ := σ) j)) hΩ g hg hσ o₁ o₂
  refine ⟨fun a => ?_, fun i => ?_⟩
  · have ha := hu.1 a
    rw [hI₁, hI₂] at ha
    rw [← descent_comap_map_ideal j (v.ideal a), ha, descent_comap_map_ideal]
  · have hi := hu.2 i
    rw [hI₁] at hi
    rw [← descent_comap_map_ideal j (v.ideal 1), Ideal.mem_comap, map_sub]
    exact hi

theorem MonicSystem.IsOptimal.extendVar (hσ₁ : Fintype.card σ + 1 ≤ N) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (h : F.IsOptimal g c v) :
    ∃ v' : Centre (Option σ) k,
      v'.Y = (fun o => o.elim (MvPowerSeries.X none) fun s => LargeCharacteristic.extendVar σ k (v.Y s)) ∧
      v'.w = (fun o => o.elim 0 v.w) ∧
      (∀ a, v'.ideal a = (v.ideal a).map (LargeCharacteristic.extendVar σ k).toRingHom) ∧
      (F.map (LargeCharacteristic.extendVar σ k).toRingHom).IsOptimal g
        (fun i => LargeCharacteristic.extendVar σ k (c i)) v' := by
  obtain ⟨v', hY, hw, hI, h'⟩ := LargeCharacteristic.MonicSystem.transport_admissible_extendVar F h.1
  exact ⟨v', hY, hw, hI, h', by
    rw [hw, transport_psi_option_zero g hσ₁, h.2, LargeCharacteristic.CharZero.MonicSystem.inv_extendVar F g hg hσ hσ₁]⟩

theorem MonicSystem.inv_initialSystem (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g = F.inv g := by
  obtain ⟨Ω, _, _, ⟨j⟩, hΩ⟩ := CharZero.exists_isSaturatedField k
  obtain ⟨v', hY, hw', -, hopt'⟩ := LargeCharacteristic.CharZero.MonicSystem.IsOptimal.map_of_ringHom F g hg hσ j hopt
  rw [monicSystemUnique_map_standard_eq j w hw v' hY hw'] at hopt'
  have hc : (fun i => MvPowerSeries.map j ((0 : ι → MvPowerSeries σ k) i)) = 0 := by
    funext i
    simp
  rw [hc] at hopt'
  have h₁ := LargeCharacteristic.CharZero.MonicSystem.inv_map_of_ringHom (F.initialSystem w) g hg hσ j
  rw [transport_initialSystem_map] at h₁
  rw [← h₁, LargeCharacteristic.CharZero.MonicSystem.scaling_inv_initialSystem_eq (F.map (MvPowerSeries.map (σ := σ) j)) hΩ g hg hσ w hw
    hopt', LargeCharacteristic.CharZero.MonicSystem.inv_map_of_ringHom F g hg hσ j]

theorem MonicSystem.IsOptimal.initialSystem (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).IsOptimal g 0 (Centre.standard w hw) := by
  obtain ⟨Ω, _, _, ⟨j⟩, hΩ⟩ := CharZero.exists_isSaturatedField k
  obtain ⟨v', hY, hw', hI, hopt'⟩ := LargeCharacteristic.CharZero.MonicSystem.IsOptimal.map_of_ringHom F g hg hσ j hopt
  have hv := monicSystemUnique_map_standard_eq j w hw v' hY hw'
  rw [hv] at hopt' hI
  have hc : (fun i => MvPowerSeries.map j ((0 : ι → MvPowerSeries σ k) i)) = 0 := by
    funext i
    simp
  rw [hc] at hopt'
  have hΩopt := LargeCharacteristic.CharZero.MonicSystem.scaling_initialSystem_isOptimal (F.map (MvPowerSeries.map (σ := σ) j)) hΩ g hg hσ
    w hw hopt'
  rw [← transport_initialSystem_map] at hΩopt
  refine ⟨⟨hopt.1.1, fun i l hl1 hl => ?_⟩, ?_⟩
  · have hm := hΩopt.1.2 i l hl1 hl
    rw [hI] at hm
    rw [← descent_comap_map_ideal j ((Centre.standard w hw).ideal l), Ideal.mem_comap]
    simpa [Polynomial.coeff_map] using hm
  · rw [LargeCharacteristic.CharZero.MonicSystem.inv_initialSystem F g hg hσ w hw hopt]
    exact hopt.2

end Unique

end LargeCharacteristic.CharZero

end
