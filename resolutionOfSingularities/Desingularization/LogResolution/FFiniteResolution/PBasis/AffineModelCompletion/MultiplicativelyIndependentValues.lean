import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem exists_multiplicativelyIndependentValues_lt_one (κ : Subfield Ω) (L : IntermediateField κ Ω) (hV : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) :
    1 ≤ Desingularization.rationalRank (Desingularization.restrict w L) ∧ ∃ z : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → Ω, (∀ j, z j ∈ L) ∧ (∀ j, w (z j) < 1) ∧
      Desingularization.MultiplicativelyIndependentValues w z := by
  classical
  have : Algebra.EssFiniteType κ L := hV.1
  have hw : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := by
    intro c hc
    have := hV.2.1 c hc
    rw [IsScalarTower.algebraMap_apply κ L Ω]
    exact this
  obtain ⟨x0, hx00, hx01⟩ := hV.2.2
  have hone : 1 ≤ Desingularization.rationalRank (Desingularization.restrict w L) := by
    apply le_csSup (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw L).1
    refine ⟨fun _ => x0, fun _ => ?_, fun a ha => ?_⟩
    · intro h; apply hx00; simp only at h; rw [h, map_zero]
    · funext i
      fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at ha
      simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2 : (Desingularization.restrict w L x0) ^ ((-a 0).toNat) = 1 := by
          have : (Desingularization.restrict w L x0) ^ (a 0) = ((Desingularization.restrict w L x0) ^ ((-a 0).toNat))⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
          rw [this, inv_eq_one] at ha; exact ha
        exact hx01 ((pow_eq_one_iff_of_nonneg zero_le (by omega)).1 h2)
      · have h2 : (Desingularization.restrict w L x0) ^ ((a 0).toNat) = 1 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact ha
        exact hx01 ((pow_eq_one_iff_of_nonneg zero_le (by omega)).1 h2)
  refine ⟨hone, ?_⟩
  obtain ⟨x, hxL, hx⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_mem hw L
  have hx1 : ∀ j, w (x j) ≠ 1 := by
    intro j h1
    have := hx.2 (Pi.single j 1) (by
      rw [Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp [h1])
    have h2 := congrFun this j
    simp at h2
  have hx0 : ∀ j, w (x j) ≠ 0 := fun j => (map_ne_zero w).2 (hx.1 j)
  let s : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → ℤ := fun j => if w (x j) < 1 then 1 else -1
  let z : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → Ω := fun j => if w (x j) < 1 then x j else (x j)⁻¹
  have hzs : ∀ j, w (z j) = w (x j) ^ (s j) := by
    intro j; simp only [z, s]; split_ifs <;> simp
  refine ⟨z, fun j => ?_, fun j => ?_, fun j => ?_, fun a ha => ?_⟩
  · simp only [z]; split_ifs
    · exact hxL j
    · exact L.inv_mem (hxL j)
  · simp only [z]; split_ifs with h
    · exact h
    · rw [map_inv₀]
      have : 1 < w (x j) := lt_of_le_of_ne (not_lt.1 h) (Ne.symm (hx1 j))
      exact inv_lt_one_of_one_lt₀ this
  · simp only [z]; split_ifs
    · exact hx.1 j
    · exact inv_ne_zero (hx.1 j)
  · have h2 : ∏ i, w (x i) ^ (s i * a i) = 1 := by
      rw [← ha]; refine Finset.prod_congr rfl (fun i _ => ?_); rw [hzs, ← zpow_mul]
    have h3 := hx.2 _ h2
    funext i
    have h4 := congrFun h3 i
    simp only [Pi.zero_apply, s] at h4 ⊢
    split_ifs at h4 <;> omega

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
