import Desingularization.WeakFactorization.Fans.Cobordism.PointsWithHeight
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}

private lemma sc_mem_cone_iff {d : ℕ} {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v := Iff.rfl

private lemma sc_zero_mem {d : ℕ} (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s :=
  sc_mem_cone_iff.2 ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

private lemma sc_add_mem {d : ℕ} {s : Finset (Fin d → ℤ)} {x y : Fin d → ℚ} (hx : x ∈ rationalCone s)
    (hy : y ∈ rationalCone s) : x + y ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := sc_mem_cone_iff.1 hx
  obtain ⟨c', hc', rfl⟩ := sc_mem_cone_iff.1 hy
  refine sc_mem_cone_iff.2 ⟨fun v => c v + c' v, fun v => add_nonneg (hc v) (hc' v), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib]

private lemma sc_smul_mem {d : ℕ} {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {t : ℚ} (ht : 0 ≤ t)
    (hx : x ∈ rationalCone s) : t • x ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := sc_mem_cone_iff.1 hx
  refine sc_mem_cone_iff.2 ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  simp only [Finset.smul_sum, mul_smul]

private lemma sc_gen_mem {d : ℕ} {s : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ s) :
    toRatVec v ∈ rationalCone s := by
  refine sc_mem_cone_iff.2 ⟨fun w => if w = v then 1 else 0, fun w => by by_cases hw : w = v <;> simp [hw], ?_⟩
  simp [ite_smul, hv]

private lemma sc_sum_mem {d : ℕ} {s : Finset (Fin d → ℤ)} {ι : Type*} (I : Finset ι) (c : ι → ℚ)
    (z : ι → Fin d → ℚ) (hc : ∀ i ∈ I, 0 ≤ c i) (hz : ∀ i ∈ I, z i ∈ rationalCone s) :
    ∑ i ∈ I, c i • z i ∈ rationalCone s := by
  classical
  revert hc hz
  refine Finset.induction_on I ?_ ?_
  · intro _ _
    simpa using sc_zero_mem s
  · intro a I ha ih hc hz
    rw [Finset.sum_insert ha]
    exact sc_add_mem (sc_smul_mem (hc a (Finset.mem_insert_self a I)) (hz a (Finset.mem_insert_self a I)))
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)) (fun i hi => hz i (Finset.mem_insert_of_mem hi)))

private lemma sc_cone_mono {d : ℕ} {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) :
    rationalCone s ⊆ rationalCone t := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := sc_mem_cone_iff.1 hx
  exact sc_sum_mem s c toRatVec (fun v _ => hc v) (fun v hv => sc_gen_mem (h hv))

private lemma sc_projRat_sum {ι : Type*} (I : Finset ι) (c : ι → ℚ) (z : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ I, c i • z i) = ∑ i ∈ I, c i • projRat (z i) := by
  funext j
  simp [projRat, Finset.sum_apply]

private lemma sc_heightCoord_sum {ι : Type*} (I : Finset ι) (c : ι → ℚ) (z : ι → Fin (m + 1) → ℚ) :
    heightCoord (∑ i ∈ I, c i • z i) = ∑ i ∈ I, c i * heightCoord (z i) := by
  simp [heightCoord, Finset.sum_apply]

theorem generator_mem_support_of_admissible (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ)
    {σ₀ P Q : Finset (Fin m → ℤ)} (hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) {p : Fin (m + 1) → ℤ}
    (hp : p ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) :
    projRat (toRatVec p) ∈ rationalCone σ₀ ∧ 0 ≤ heightCoord (toRatVec p) ∧ heightCoord (toRatVec p) ≤ upperHeight Δ₀ Δ' ψ (projRat (toRatVec p)) := by
  obtain ⟨hσ₀, hP, hQ, hQs, -⟩ := hg
  rcases Finset.mem_union.1 hp with hp | hp
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    rw [show lowerVertex v = liftWithHeight v 0 from rfl, toRatVec_liftWithHeight, Int.cast_zero,
      projRat_pointWithHeight, heightCoord_pointWithHeight]
    have hvc : toRatVec v ∈ rationalCone σ₀ := sc_gen_mem (hP hv)
    exact ⟨hvc, le_rfl, upperHeight_nonneg hFC hGC hGI h hσ₀ hvc⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    rw [toRatVec_upperVertex hGI h (mem_rays_of_mem_cone_mem hQ hw), projRat_pointWithHeight,
      heightCoord_pointWithHeight]
    have hwc : toRatVec w ∈ rationalCone σ₀ := hQs (sc_gen_mem hw)
    exact ⟨hwc, upperHeight_nonneg hFC hGC hGI h hσ₀ hwc, le_rfl⟩

theorem mem_support_of_mem_admissible_cone (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ)
    {σ₀ P Q : Finset (Fin m → ℤ)} (hg : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ rationalCone (P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ))) :
    projRat x ∈ rationalCone σ₀ ∧ 0 ≤ heightCoord x ∧ heightCoord x ≤ upperHeight Δ₀ Δ' ψ (projRat x) := by
  obtain ⟨c, hc, rfl⟩ := sc_mem_cone_iff.1 hx
  have hσ₀ : σ₀ ∈ Δ₀.cones := hg.1
  have key : ∀ g ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ),
      projRat (toRatVec g) ∈ rationalCone σ₀ ∧ 0 ≤ heightCoord (toRatVec g) ∧
        heightCoord (toRatVec g) ≤ upperHeight Δ₀ Δ' ψ (projRat (toRatVec g)) :=
    fun g hgm => generator_mem_support_of_admissible hFC hGC hGI h hg hgm
  rw [sc_projRat_sum, sc_heightCoord_sum]
  refine ⟨sc_sum_mem _ _ _ (fun g _ => hc g) (fun g hgm => (key g hgm).1),
    Finset.sum_nonneg (fun g hgm => mul_nonneg (hc g) (key g hgm).2.1), ?_⟩
  calc ∑ g ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ), c g * heightCoord (toRatVec g)
      ≤ ∑ g ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ),
          c g * upperHeight Δ₀ Δ' ψ (projRat (toRatVec g)) :=
        Finset.sum_le_sum (fun g hgm => mul_le_mul_of_nonneg_left (key g hgm).2.2 (hc g))
    _ ≤ _ := sum_mul_upperHeight_le hFC hGC h hσ₀ _ c (fun g => projRat (toRatVec g))
        (fun g _ => hc g) (fun g hgm => (key g hgm).1)

theorem exists_admissible_mem_cone_of_le_upperHeight (hFC : RefinementCoversCones) (hGC : UpperHeightConcave) (hGI : UpperHeightIntegralOnRays) (h : CobordismHypotheses Δ₀ Δ' ψ) :
    ∀ (n : ℕ) (σ₀ : Finset (Fin m → ℤ)), σ₀ ∈ Δ₀.cones → σ₀.card = n →
    ∀ u ∈ rationalCone σ₀, ∀ y : ℚ, 0 ≤ y → y ≤ upperHeight Δ₀ Δ' ψ u →
      ∃ P Q, AdmissibleFacePair Δ₀ Δ' σ₀ P Q ∧ pointWithHeight u y ∈ rationalCone (P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) := by
  intro n
  induction n with
  | zero =>
    intro σ₀ hσ₀ hcard u hu y hy0 hyu
    have hσe : σ₀ = ∅ := Finset.card_eq_zero.1 hcard
    subst hσe
    obtain ⟨c, -, rfl⟩ := sc_mem_cone_iff.1 hu
    rw [Finset.sum_empty, upperHeight_zero hFC hGC h hσ₀] at hyu
    rw [Finset.sum_empty]
    have hy : y = 0 := le_antisymm hyu hy0
    subst hy
    obtain ⟨Q, hQ, -⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ (sc_zero_mem ∅)
    refine ⟨∅, Q, ⟨hσ₀, Finset.empty_subset _, mem_cones_of_mem_maximalRefiningCones hQ,
      cone_subset_of_mem_maximalRefiningCones hQ, by simp⟩, ?_⟩
    have h00 : pointWithHeight (0 : Fin m → ℚ) 0 = 0 :=
      ext_projRat_heightCoord' (by rw [projRat_pointWithHeight]; rfl)
        (by rw [heightCoord_pointWithHeight]; rfl)
    rw [h00]
    exact sc_zero_mem _
  | succ n ih =>
    intro σ₀ hσ₀ hcard u hu y hy0 hyu
    have hne : σ₀.Nonempty := Finset.card_pos.1 (by rw [hcard]; omega)
    obtain ⟨p, hpσ, hpmin⟩ := Finset.exists_min_image σ₀ (fun v => toLex v) hne
    have hσ₁ : σ₀.erase p ∈ Δ₀.cones := Δ₀.face_mem σ₀ hσ₀ _ (Finset.erase_subset p σ₀)
    have hcard₁ : (σ₀.erase p).card = n := by rw [Finset.card_erase_of_mem hpσ, hcard]; omega
    have hlex : lexAbove σ₀ p = σ₀ := by
      unfold lexAbove
      exact Finset.filter_true_of_mem (fun v hv => hpmin v hv)
    obtain ⟨c, hc, hu_eq⟩ := sc_mem_cone_iff.1 hu
    obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = ∑ v ∈ σ₀.erase p, c v • toRatVec v := ⟨_, rfl⟩
    have hsplit : u = u₁ + c p • toRatVec p := by
      rw [hu_eq, hu₁, Finset.sum_erase_add _ _ hpσ]
    have hu₁σ₁ : u₁ ∈ rationalCone (σ₀.erase p) := sc_mem_cone_iff.2 ⟨c, hc, hu₁⟩
    have hu₁σ₀ : u₁ ∈ rationalCone σ₀ := sc_cone_mono (Finset.erase_subset p σ₀) hu₁σ₁
    have hpc : toRatVec p ∈ rationalCone σ₀ := sc_gen_mem hpσ
    have hlow : toRatVec (lowerVertex p) = pointWithHeight (toRatVec p) 0 := by
      rw [show lowerVertex p = liftWithHeight p 0 from rfl, toRatVec_liftWithHeight, Int.cast_zero]
    by_cases hcase : y ≤ upperHeight Δ₀ Δ' ψ u₁
    · obtain ⟨P₁, Q₁, hg₁, hmem₁⟩ := ih (σ₀.erase p) hσ₁ hcard₁ u₁ hu₁σ₁ y hy0 hcase
      obtain ⟨-, hP₁, hQ₁, hQ₁s, hlex₁⟩ := hg₁
      refine ⟨insert p P₁, Q₁, ⟨hσ₀, Finset.insert_subset hpσ (hP₁.trans (Finset.erase_subset p σ₀)), hQ₁,
        hQ₁s.trans (sc_cone_mono (Finset.erase_subset p σ₀)), ?_⟩, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.1 hq with hq | hq
        · rw [hq, hlex]
          exact hQ₁s.trans (sc_cone_mono (Finset.erase_subset p σ₀))
        · refine (hlex₁ q hq).trans (sc_cone_mono ?_)
          unfold lexAbove
          exact Finset.filter_subset_filter _ (Finset.erase_subset p σ₀)
      · have e : pointWithHeight u y = pointWithHeight u₁ y + c p • toRatVec (lowerVertex p) := by
          rw [hlow, smul_pointWithHeight, pointWithHeight_add, mul_zero, add_zero, ← hsplit]
        rw [e]
        refine sc_add_mem (sc_cone_mono ?_ hmem₁) (sc_smul_mem (hc p) (sc_gen_mem ?_))
        · exact Finset.union_subset_union (Finset.image_subset_image (Finset.subset_insert p P₁))
            (Finset.Subset.refl _)
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self p P₁))
    · push_neg at hcase
      obtain ⟨Gf, hGf⟩ := exists_linear_majorants_upperHeight hGC h hσ₀
      have hlin : ∀ Q, Gf Q u = Gf Q u₁ + c p * Gf Q (toRatVec p) := fun Q => by
        rw [hsplit, map_add, map_smul, smul_eq_mul]
      obtain ⟨Q₁, hQ₁M, hu₁Q₁⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ hu₁σ₀
      have hB : ((maximalRefiningCones Δ' σ₀).filter (fun Q => Gf Q u₁ < y)).Nonempty := by
        refine ⟨Q₁, Finset.mem_filter.2 ⟨hQ₁M, ?_⟩⟩
        rw [(hGf Q₁ hQ₁M u₁ hu₁σ₀).2.2 hu₁Q₁] at hcase
        exact hcase
      have hpos : ∀ Q ∈ (maximalRefiningCones Δ' σ₀).filter (fun Q => Gf Q u₁ < y),
          0 < Gf Q (toRatVec p) := by
        intro Q hQ
        obtain ⟨hQM, hQlt⟩ := Finset.mem_filter.1 hQ
        have h1 : y ≤ Gf Q u := hyu.trans (hGf Q hQM u hu).1
        have h3 : 0 < c p * Gf Q (toRatVec p) := by linarith [hlin Q]
        by_contra hh
        push_neg at hh
        nlinarith [hc p]
      obtain ⟨Qs, hQsB, hQsmin⟩ := Finset.exists_min_image _
        (fun Q => (Gf Q u - y) / Gf Q (toRatVec p)) hB
      obtain ⟨hQsM, hQslt⟩ := Finset.mem_filter.1 hQsB
      have hGs := hpos Qs hQsB
      obtain ⟨T, hT⟩ : ∃ T, T = (Gf Qs u - y) / Gf Qs (toRatVec p) := ⟨_, rfl⟩
      have hTG : T * Gf Qs (toRatVec p) = Gf Qs u - y := by rw [hT]; exact div_mul_cancel₀ _ (ne_of_gt hGs)
      have h1s : y ≤ Gf Qs u := hyu.trans (hGf Qs hQsM u hu).1
      have hT0 : 0 ≤ T := by rw [hT]; exact div_nonneg (sub_nonneg.2 h1s) hGs.le
      have hTc : T ≤ c p := by
        by_contra hh
        push_neg at hh
        have := mul_lt_mul_of_pos_right hh hGs
        linarith [hlin Qs]
      obtain ⟨x, hxdef⟩ : ∃ x, x = u₁ + (c p - T) • toRatVec p := ⟨_, rfl⟩
      have hxu : x = u - T • toRatVec p := by rw [hxdef, hsplit, sub_smul]; abel
      have hxσ : x ∈ rationalCone σ₀ := by
        rw [hxdef]; exact sc_add_mem hu₁σ₀ (sc_smul_mem (sub_nonneg.2 hTc) hpc)
      have hGx : ∀ Q, Gf Q x = Gf Q u - T * Gf Q (toRatVec p) := fun Q => by
        rw [hxu, map_sub, map_smul, smul_eq_mul]
      have hxy : upperHeight Δ₀ Δ' ψ x = y := by
        apply le_antisymm
        · have := (hGf Qs hQsM x hxσ).1
          rw [hGx] at this
          linarith
        · obtain ⟨Q', hQ'M, hxQ'⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ hxσ
          rw [(hGf Q' hQ'M x hxσ).2.2 hxQ', hGx]
          have h1' : y ≤ Gf Q' u := hyu.trans (hGf Q' hQ'M u hu).1
          have h2' := hlin Q'
          by_cases hB' : Gf Q' u₁ < y
          · have hQ'B : Q' ∈ (maximalRefiningCones Δ' σ₀).filter (fun Q => Gf Q u₁ < y) :=
              Finset.mem_filter.2 ⟨hQ'M, hB'⟩
            have hG' := hpos Q' hQ'B
            have hmin : (Gf Qs u - y) / Gf Qs (toRatVec p) ≤ (Gf Q' u - y) / Gf Q' (toRatVec p) :=
              hQsmin Q' hQ'B
            rw [← hT, le_div_iff₀ hG'] at hmin
            linarith
          · push_neg at hB'
            rcases le_or_gt 0 (Gf Q' (toRatVec p)) with hg | hg
            · nlinarith [mul_nonneg (sub_nonneg.2 hTc) hg]
            · nlinarith [mul_nonneg hT0 (neg_nonneg.2 hg.le)]
      obtain ⟨Qx, hQxM, hxQx⟩ := exists_maximalRefiningCone_mem hFC h hσ₀ hxσ
      obtain ⟨d, hd, hxeq⟩ := sc_mem_cone_iff.1 hxQx
      have hw : ∀ w ∈ Qx, toRatVec (upperVertex Δ₀ Δ' ψ w) =
          pointWithHeight (toRatVec w) (upperHeight Δ₀ Δ' ψ (toRatVec w)) := fun w hw =>
        toRatVec_upperVertex hGI h (mem_rays_of_mem_cone_mem (mem_cones_of_mem_maximalRefiningCones hQxM) hw)
      have hpt : pointWithHeight x y = ∑ w ∈ Qx, d w • toRatVec (upperVertex Δ₀ Δ' ψ w) := by
        apply ext_projRat_heightCoord'
        · rw [projRat_pointWithHeight, sc_projRat_sum, hxeq]
          refine Finset.sum_congr rfl (fun w hw' => ?_)
          rw [hw w hw', projRat_pointWithHeight]
        · rw [heightCoord_pointWithHeight, sc_heightCoord_sum, ← hxy, hxeq,
            upperHeight_sum_smul_of_maximal hGC h hσ₀ hQxM d hd]
          refine Finset.sum_congr rfl (fun w hw' => ?_)
          rw [hw w hw', heightCoord_pointWithHeight]
      have hsum : pointWithHeight u y = pointWithHeight x y + T • toRatVec (lowerVertex p) := by
        rw [hlow, smul_pointWithHeight, pointWithHeight_add, mul_zero, add_zero, hxu, sub_add_cancel]
      refine ⟨{p}, Qx, ⟨hσ₀, Finset.singleton_subset_iff.2 hpσ, mem_cones_of_mem_maximalRefiningCones hQxM,
        cone_subset_of_mem_maximalRefiningCones hQxM, fun q hq => ?_⟩, ?_⟩
      · rw [Finset.mem_singleton.1 hq, hlex]
        exact cone_subset_of_mem_maximalRefiningCones hQxM
      · rw [hsum, hpt]
        exact sc_add_mem (sc_sum_mem Qx d _ (fun w _ => hd w)
            (fun w hw' => sc_gen_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw'))))
          (sc_smul_mem hT0 (sc_gen_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_singleton_self p)))))

theorem supportCharacterization_of (hFC : RefinementCoversCones) (hGI : UpperHeightIntegralOnRays) (hGC : UpperHeightConcave) : SupportCharacterization := by
  intro m' D0 D1 f h S hS x
  simp only [SimplicialFan.support, RegularFan.support, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨σ, hσ, hx⟩
    rw [hS] at hσ
    obtain ⟨σ₀, P, Q, hg, rfl⟩ := mem_cobordismCones_iff''.1 hσ
    obtain ⟨h1, h2, h3⟩ := mem_support_of_mem_admissible_cone hFC hGC hGI h hg hx
    exact ⟨⟨σ₀, hg.1, h1⟩, h2, h3⟩
  · rintro ⟨⟨σ₀, hσ₀, hu⟩, h0, hle⟩
    obtain ⟨P, Q, hg, hmem⟩ := exists_admissible_mem_cone_of_le_upperHeight hFC hGC hGI h σ₀.card σ₀ hσ₀ rfl
      _ hu _ h0 hle
    rw [pointWithHeight_projRat_heightCoord] at hmem
    exact ⟨_, by rw [hS]; exact admissibleFacePair_mem_cobordismCones hg, hmem⟩

end Desingularization.WeakFactorization.Fans.Cobordism
