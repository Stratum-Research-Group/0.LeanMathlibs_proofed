import Desingularization.SemistableReduction.LevelModels.RationalCones.UnimodularTriangulation

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem exists_maximal_superset_mem {r : ℕ} (T : Finset (Finset (Fin r → ℤ))) {t : Finset (Fin r → ℤ)} (ht : t ∈ T) :
    ∃ t' ∈ T, t ⊆ t' ∧ ∀ u ∈ T, t' ⊆ u → u = t' := by
  obtain ⟨b, hb, hmax⟩ := T.exists_le_maximal ht
  exact ⟨b, hmax.1, hb, fun u hu hbu => le_antisymm (hmax.2 hu hbu) hbu⟩

theorem sum_smul_mem_rationalCone_of_eq_zero {r : ℕ} {s t : Finset (Fin r → ℤ)} (a : (Fin r → ℤ) → ℚ) (ha : ∀ v, 0 ≤ a v)
    (h0 : ∀ v ∈ t, v ∉ s → a v = 0) : (∑ v ∈ t, a v • (fun i => (v i : ℚ))) ∈ rationalCone s := by
  classical
  refine ⟨fun v => if v ∈ t then a v else 0, fun v => by
    by_cases hv : v ∈ t <;> simp [hv, ha v], ?_⟩
  have e1 : ∑ v ∈ t, a v • (fun i => (v i : ℚ)) = ∑ v ∈ t ∩ s, a v • (fun i => (v i : ℚ)) := by
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hv' => ?_).symm
    rw [h0 v hv (fun hs => hv' (Finset.mem_inter.2 ⟨hv, hs⟩)), zero_smul]
  have e2 : ∑ v ∈ s, (if v ∈ t then a v else 0) • (fun i => (v i : ℚ)) =
      ∑ v ∈ t ∩ s, a v • (fun i => (v i : ℚ)) := by
    rw [← Finset.sum_subset (Finset.inter_subset_right : t ∩ s ⊆ s)
      (f := fun v => (if v ∈ t then a v else 0) • (fun i => (v i : ℚ)))
      (fun v hv hv' => by
        have : v ∉ t := fun ht => hv' (Finset.mem_inter.2 ⟨ht, hv⟩)
        simp [this])]
    exact Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_inter.1 hv).1]
  rw [e1, e2]

theorem rationalCone_mono {r : ℕ} {s t : Finset (Fin r → ℤ)} (h : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  rintro x ⟨a, ha, rfl⟩
  exact sum_smul_mem_rationalCone_of_eq_zero a ha fun v hv hv' => absurd (h hv) hv'

theorem exists_le_add_mul_of_le_on_face {r' r : ℕ} {Vj : Finset (Fin r' → ℤ)} {Vi : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {Tj : Finset (Finset (Fin r' → ℤ))} {Ti : Finset (Finset (Fin r → ℤ))} {ωj : (Fin r' → ℤ) → ℤ}
    {ωi : (Fin r → ℤ) → ℤ} (gm : (Fin r' → ℤ) →+ (Fin r → ℤ)) (hTi : IsUnimodularTriangulation Vi ℓ c Ti)
    (hback : ∀ t ∈ Ti, (∀ v ∈ t, toRatVec v ∈ rationalCone (Vj.image gm)) → ∃ s ∈ Tj, s.image gm = t)
    (hω : ∀ s ∈ Tj, ∀ v ∈ s, ωi (gm v) = ωj v)
    (u : (Fin r → ℤ) →+ ℤ) (hu : ∀ v ∈ Vi, 0 ≤ u v) (hu0 : ∀ v, v ∈ Vj.image gm ↔ v ∈ Vi ∧ u v = 0)
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : ∀ s ∈ Tj, ∀ w ∈ s, ωj w ≤ φ (gm w)) :
    ∃ N : ℕ, ∀ t ∈ Ti, ∀ w ∈ t, ωi w ≤ φ w + N * u w := by
  classical
  refine ⟨(Ti.biUnion id).sup fun w => (ωi w - φ w).toNat, fun t ht w hw => ?_⟩
  have hN : (ωi w - φ w).toNat ≤ (Ti.biUnion id).sup fun w => (ωi w - φ w).toNat :=
    Finset.le_sup (f := fun w => (ωi w - φ w).toNat) (Finset.mem_biUnion.2 ⟨t, ht, hw⟩)
  set N := (Ti.biUnion id).sup fun w => (ωi w - φ w).toNat with hNdef
  obtain ⟨a, ha, hwa⟩ := (hTi.2.1 t ht).1 w hw
  have e := map_eq_sum_mul_of_toQ_eq_sum u Vi a w hwa
  have hnn : ∀ v ∈ Vi, 0 ≤ a v * (u v : ℚ) := fun v hv => mul_nonneg (ha v) (by exact_mod_cast hu v hv)
  have huw : 0 ≤ u w := by
    have : (0 : ℚ) ≤ (u w : ℚ) := by rw [e]; exact Finset.sum_nonneg hnn
    exact_mod_cast this
  rcases huw.eq_or_lt with h0 | hpos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by rw [← e, ← h0]; simp)
    have hwf : toRatVec w ∈ rationalCone (Vj.image gm) := by
      rw [hwa]
      refine sum_smul_mem_rationalCone_of_eq_zero a ha fun v hv hv' => ?_
      rcases mul_eq_zero.1 (hz v hv) with h1 | h1
      · exact h1
      · exact absurd ((hu0 v).2 ⟨hv, by exact_mod_cast h1⟩) hv'
    have hsing : ({w} : Finset (Fin r → ℤ)) ∈ Ti := hTi.1 t ht {w} (by simpa using hw)
    obtain ⟨s, hs, hsw⟩ := hback {w} hsing (by intro v hv; rw [Finset.mem_singleton.1 hv]; exact hwf)
    have : w ∈ s.image gm := by rw [hsw]; simp
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 this
    rw [hω s hs w₀ hw₀, ← h0]
    simpa using hφ s hs w₀ hw₀
  · have h1 : ωi w - φ w ≤ (N : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast hN)
    have h2 : (N : ℤ) ≤ N * u w := by nlinarith [Int.natCast_nonneg N]
    linarith

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
