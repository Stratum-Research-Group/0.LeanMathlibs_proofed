import Desingularization.SemistableReduction.LevelModels.RationalCones.RationalCone

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem nonneg_of_mem_rationalCone {r : ℕ} (ψ : (Fin r → ℤ) →+ ℤ) {s : Finset (Fin r → ℤ)}
    (hψ : ∀ v ∈ s, 0 ≤ ψ v) (n : Fin r → ℤ) (hn : toRatVec n ∈ rationalCone s) : 0 ≤ ψ n := by
  obtain ⟨a, ha, hna⟩ := hn
  have e1 := map_eq_sum_mul_of_toQ_eq_sum ψ s a n hna
  have key : (0 : ℚ) ≤ (ψ n : ℚ) := by
    rw [e1]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (ha v) (by exact_mod_cast hψ v hv)
  exact_mod_cast key

theorem toRatVec_mem_rationalCone_self {r : ℕ} {V : Finset (Fin r → ℤ)} {v : Fin r → ℤ} (hv : v ∈ V) :
    toRatVec v ∈ rationalCone V := by
  classical
  refine ⟨fun u => if u = v then 1 else 0, fun u => by by_cases h : u = v <;> simp [h], ?_⟩
  rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd hv h)]
  funext i
  simp [toRatVec]

theorem nonneg_of_nonneg_on_cells {r : ℕ} {Vc : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} (h : IsUnimodularTriangulation Vc ℓ c T)
    (ψ : (Fin r → ℤ) →+ ℤ) (hψ : ∀ s ∈ T, ∀ w ∈ s, 0 ≤ ψ w) : ∀ v ∈ Vc, 0 ≤ ψ v := by
  intro v hv
  obtain ⟨s, hs, hvs⟩ := h.2.2.1 _ (toRatVec_mem_rationalCone_self hv)
  exact nonneg_of_mem_rationalCone ψ (hψ s hs) v hvs

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
