import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogGerm.ConeStratumSteps
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.Invariant.AnyField

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section ConePreLift

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

private theorem logSystemInv_le_map_inv {A κ : Type u} [CommRing A] [Field κ] {σ τ ι : Type}
    [Fintype τ] (G : MonicSystem (MvPowerSeries σ A) ι)
    (Φ : MvPowerSeries σ A ≃+* MvPowerSeries τ κ) :
    logSystemInv g G ≤ (G.map Φ.toRingHom).inv g := by
  unfold logSystemInv
  exact iInf_le_of_le κ <| iInf_le_of_le inferInstance <| iInf_le_of_le τ <|
    iInf_le_of_le inferInstance <| iInf_le _ Φ

set_option maxHeartbeats 1600000 in
theorem logCone_restrict_inv_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j) {w : Fin a → ℚ} (hwN : ∀ j, w j = (nY j : ℚ) / N)
    (hw : ∀ j, 0 < w j ∧ w j ≤ 1) [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) :
    logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) ≤ logInv1 D e g := by
  classical
  have heJ : coneStratumFamily e nE = e := funext fun j => if_pos (hpos j)
  have hN : 0 < N := hS.N_pos
  have hw1 : ∀ j, nY j ≤ N := fun j => by
    have h := (hw j).2
    rw [hwN j, div_le_one (by exact_mod_cast hN)] at h
    exact_mod_cast h
  have hnt := coneStratum_nontrivial hS
  obtain ⟨φ, hφ, htf, hY, hu, he, hsurj, α, hα⟩ := coneStratum_projection hS hw1
  obtain ⟨F₀, hF₀⟩ := LocalInvariant.exists_isCharacteristicSystem hφ.isProjection
    (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
  have hDD := coneStratum_isClassDD hS hw1
  have hadm := coneStratum_admissible hS hw1 hφ htf hY hF₀
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hS.germ.prime_residueChar⟩
  have : CharP (ResidueField (logStratum D (coneStratumFamily e nE)))
      (ringChar (ResidueField D)) := by
    rw [← coneStratum_ringChar hS]
    exact ringChar.charP _
  obtain ⟨n, hn1, hn, -⟩ := hS.germ.equidimensional
  have hnaf : a + f + s = n := by
    have h := hS.preLift.2.1
    rw [h] at hn
    exact_mod_cast hn
  have hσ : Fintype.card (Fin a ⊕ ConeStratumFree f nE) ≤ Ng := by
    have h := Fintype.card_subtype_le (fun j : Fin s => nE j = 0)
    simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢
    omega
  have hdimS : ringKrullDim (logStratum D (coneStratumFamily e nE)) < Ng := by
    refine lt_of_le_of_lt (ringKrullDim_quotient_le _) ?_
    rw [hn]
    exact_mod_cast (show n < Ng by omega)
  have hrat : ∀ t, ∃ q : ℚ, coneStratumWeight (ConeStratumFree f nE) N nY t = q := by
    rintro (j | t)
    · exact ⟨(nY j : ℚ) / N, by simp [coneStratumWeight]⟩
    · exact ⟨0, by simp [coneStratumWeight]⟩
  have hcomp := coneStratumSeriesEquiv_comp_logConeRestrict x Y e N nY nE α
  have hroots := coneStratum_roots_cone_subset (F := F) (φ := φ) (α := α)
    hS hw1 hF hφ htf hY hu he hsurj hα hF₀
  calc logSystemInv g (F.map (logConeRestrict x Y e N nY nE))
      ≤ ((F.map (logConeRestrict x Y e N nY nE)).map
          (coneStratumSeriesEquiv a α).toRingHom).inv g :=
        logSystemInv_le_map_inv g (F.map (logConeRestrict x Y e N nY nE))
          (coneStratumSeriesEquiv a α)
    _ = (F.map (coneStratumRestrict a α)).inv g := by
        rw [MonicSystem.map_map, hcomp]
    _ ≤ (F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).inv g := by
        refine le_iInf₂ fun c C => le_iInf fun hQ => ?_
        have hadmG := coneStratum_admissible_of_roots (P := F.map (coneStratumRestrict a α))
          (Q := F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)) hroots hQ
        exact (F.map (coneStratumRestrict a α)).inv_le g hadmG
    _ ≤ F₀.inv g := F₀.inv_initialSystem_le g hg hσ _
        (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY) hrat hadm
    _ = ClassDD.inv (logStratum D (coneStratumFamily e nE)) g :=
        (ClassDD.inv_eq_inv hDD g hg hdimS hφ hsurj hF₀).symm
    _ = logInv1 D (coneStratumFamily e nE) g := by
        rw [logInv1, dif_pos hnt]
    _ = logInv1 D e g := by
        rw [heJ]

end ConePreLift

end LargeCharacteristic.Mixed

end
