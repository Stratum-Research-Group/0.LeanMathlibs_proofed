import Desingularization.LogResolution.ThickLocalUniformization.PointExtensionToCompletion
open Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {R : Subring Ω}

theorem completionImage_subset_closure (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R) : completionImage R ⊆ closure (R : Set Ω) := by
  rw [completionImage_eq_range hR hN]
  rintro _ ⟨c, rfl⟩
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ c
  exact mem_closure_of_tendsto (ExtensionToCompletion.tendsto_extendToCompletionFun_mk _ _ (isAdmissible_normLtOneIdeal_subtype hR) (IsNoetherian.noetherian _) s)
    (Eventually.of_forall fun n => (s n).2)

theorem closure_subset_completionImage (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R)
    (hch : ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : R, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal R ^ N) : closure (R : Set Ω) ⊆ completionImage R := by
  intro x hx
  choose ε hε hch using hch
  have h1 : ∀ n : ℕ, ∃ r : R, ‖x - r‖ < 1 / (n + 1) ∧ ∀ N ≤ n, ‖x - r‖ < ε N := fun n => by
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (n + 1) ∧ ∀ N ≤ n, δ ≤ ε N := by
      refine ⟨min (1 / (n + 1)) ((Finset.range (n + 1)).inf' ⟨0, by simp⟩ ε), lt_min (by positivity)
        ((Finset.lt_inf'_iff _).2 fun i _ => hε i), min_le_left _ _, fun N hN' => (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hN')))⟩
    obtain ⟨r, hr, h⟩ := Metric.mem_closure_iff.1 hx δ hδ
    rw [dist_eq_norm] at h
    exact ⟨⟨r, hr⟩, h.trans_le hδ'.1, fun N hN' => h.trans_le (hδ'.2 N hN')⟩
  choose r hr hr' using h1
  let s : AdicCompletion.AdicCauchySequence (normLtOneIdeal R) R := ⟨r, fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine hch m _ ?_
    have : ((r m - r n : R) : Ω) = (x - r n) - (x - r m) := by simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt (hr' n m hmn) (hr' m m le_rfl))⟩
  rw [completionImage_eq_range hR hN]
  refine ⟨AdicCompletion.mk _ _ s, tendsto_nhds_unique
    (ExtensionToCompletion.tendsto_extendToCompletionFun_mk _ _ (isAdmissible_normLtOneIdeal_subtype hR) (IsNoetherian.noetherian _) s) ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]; exact (hr n).le

end Desingularization.LogResolution.ThickLocalUniformization.henselValues
