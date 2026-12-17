import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.Excellent.Defs

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent IsLocalRing

universe u

private theorem liftCompletion_map_weightedMonomialIdeal {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {e : ℕ} (Y : Fin e → A) (w : Fin e → ℝ) (a : ℝ) :
    (weightedMonomialIdeal Y w a).map φ = weightedMonomialIdeal (fun j => φ (Y j)) w a := by
  unfold weightedMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by simp [map_prod, map_pow]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, by simp [map_prod, map_pow]⟩

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem isInvariantLift_of_map_completion (g : Gauge (d + 2)) (hg : g.Good p)
    (hO : ExcLocal k d O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ClassDD.dIdeal (Completion O) g)
      (ClassDD.pStar (Completion O) g) (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) (fun i => algebraMap O (Completion O) (u i)) w) :
    IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w := by
  classical
  have : CharP O p := charP_of_injective_ringHom (algebraMap k O).injective p
  have : IsNoetherianRing (Completion O) := completion_isNoetherianRing O p
  have hcm : ∀ I : Ideal O, (I.map (algebraMap O (Completion O))).comap
      (algebraMap O (Completion O)) = I := fun I => flatLocal_comap_map_eq (B := Completion O) I
  obtain ⟨hw, hspan, hrank, hdim, hid, hcen, hrel⟩ := hL
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u)).map
        (algebraMap O (Completion O)) = maximalIdeal (Completion O) := by
      rw [Ideal.map_span, Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp,
        ← Set.range_comp]
      exact hspan
    rw [← hcm (Ideal.span _), h1, IsLocalRing.maximalIdeal_comap]
  · rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      ← AdicCompletion.spanFinrank_maximalIdeal_eq,
      IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact hrank
  · rw [← completion_ringKrullDim O p]
    exact hdim
  · intro a ha ha'
    have h1 : (Ideal.span (Set.range x) ⊔ weightedMonomialIdeal Y (fun j => (w j : ℝ)) a).map
        (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a := by
      rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, liftCompletion_map_weightedMonomialIdeal,
        hid a ha ha']
      rfl
    show (ClassDD.dIdeal (Completion O) g a).comap (algebraMap O (Completion O)) = _
    rw [← h1, hcm]
  · have h1 : (Ideal.span (Set.range x ∪ Set.range Y)).map (algebraMap O (Completion O)) =
        ClassDD.pStar (Completion O) g := by
      rw [Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, hcen]
      rfl
    show (ClassDD.pStar (Completion O) g).comap (algebraMap O (Completion O)) = _
    rw [← h1, hcm]
  · intro i
    obtain ⟨c, hc, hrelc⟩ := hrel i
    let II : ℕ → Ideal O := fun l =>
      weightedMonomialIdeal Y (fun j => (w j : ℝ)) l * Ideal.span {x i ^ (mu O - l)}
    let J : Ideal O := ⨆ l ∈ Finset.Icc 1 (mu O), II l
    have hmem : x i ^ mu O ∈ J := by
      rw [← hcm J, Ideal.mem_comap, map_pow]
      have h2 : algebraMap O (Completion O) (x i) ^ mu O =
          -∑ l ∈ Finset.Icc 1 (mu O), c l * algebraMap O (Completion O) (x i) ^ (mu O - l) :=
        eq_neg_of_add_eq_zero_left hrelc
      rw [h2]
      refine (Ideal.neg_mem_iff _).mpr (Ideal.sum_mem _ fun l hl => ?_)
      have hle : (II l).map (algebraMap O (Completion O)) ≤
          J.map (algebraMap O (Completion O)) :=
        Ideal.map_mono (le_iSup₂_of_le (f := fun l _ => II l) l hl le_rfl)
      apply hle
      rw [Ideal.map_mul, liftCompletion_map_weightedMonomialIdeal, Ideal.map_span,
        Set.image_singleton, map_pow]
      obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
      exact Ideal.mul_mem_mul (hc l hl1 hl2) (Ideal.mem_span_singleton_self _)
    rw [Submodule.mem_iSup_finset_iff_exists_sum] at hmem
    obtain ⟨μf, hμf⟩ := hmem
    choose z hz hzx using fun l => Ideal.mem_mul_span_singleton.mp (μf l).2
    refine ⟨fun l => -z l, fun l _ _ => (Ideal.neg_mem_iff _).mpr (hz l), ?_⟩
    rw [← hμf]
    simp only [neg_mul, Finset.sum_neg_distrib, hzx]
    exact add_neg_cancel _

end Descent

end LargeCharacteristic.Excellent

end
