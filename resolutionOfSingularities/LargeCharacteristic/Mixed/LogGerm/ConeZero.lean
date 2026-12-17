import LargeCharacteristic.Mixed.LogGerm.Cone

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logCone_rank_zero {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) {m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {u : Fin f → D} (hpre : IsLogPreLift (e := e) x Y u) {N : ℕ} (hN : 0 < N)
    {nY : Fin a → ℕ} (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun _ => (0 : ℝ)) N) :
    (logConeMap x Y e N nY (fun _ => 0)).Finite ∧
      ∀ _ : IsDomain (logConeBase x Y e N nY (fun _ => 0)),
        (letI := (logConeMap x Y e N nY (fun _ => 0)).toModule;
          genericRank (MvPolynomial (LogConeVar a (fun _ : Fin s => (0 : ℕ)))
            (logConeBase x Y e N nY (fun _ => 0))) (logGr x Y e N nY (fun _ => 0))) = logMu D e := by
  have := hD.isNoetherianRing
  have := hD.isReduced
  have hmem' : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (((fun _ : Fin s => (0 : ℕ)) j : ℕ) : ℝ)) N := by
    intro i
    simpa using hmem i
  refine ⟨logConeNc_map_finite_of_mem hmem', fun hdom => ?_⟩
  exact logCone_rank_of_index hD hpre hN hnY hmem' ⟨0, hs⟩

end LargeCharacteristic.Mixed

end
