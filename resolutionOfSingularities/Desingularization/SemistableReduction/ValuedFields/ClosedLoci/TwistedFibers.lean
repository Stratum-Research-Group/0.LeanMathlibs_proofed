import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberRoots
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberPolynomial

variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

theorem twist_radius {p : ℕ} (hp : 2 ≤ p) {r : ℕ} {W : Fin j → series j E} (h : IsTower p r W) :
    ∀ c : ℝ, 0 ≤ c → c < 1 → ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : E →+* H),
        iso ι → ∀ e : Fin j → H, IsInDomain e → (∀ m, ‖eval ι W e m‖ ≤ c) → ∀ m, ‖e m‖ ≤ ρ := by
  induction h with
  | base v hv =>
    intro c hc0 hc1
    obtain ⟨v', hv'A, h1, _⟩ := automorphism_inv hv
    refine ⟨c, hc0, hc1, fun H _ _ _ ι hι e he hz m => ?_⟩
    rw [← eval_inverse hι (automorphism_coeff_zero hv) hv'A h1 he]
    exact norm_eval_le (coeff_zero_map ι hι hv'A) hc0 hc1.le hz m
  | step r w a π v hw _ hπ1 hv ih =>
    intro c hc0 hc1
    have hc₁0 : 0 ≤ max c (max ‖π‖ (c ^ ((p : ℝ)⁻¹))) := le_max_of_le_left hc0
    have hc₁1 : max c (max ‖π‖ (c ^ ((p : ℝ)⁻¹))) < 1 := max_lt hc1 (radius_lt_one hp hπ1 hc0 hc1)
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ih _ hc₁0 hc₁1
    refine ⟨ρ, hρ0, hρ1, fun H _ _ _ ι hι e he hz => hρ H ι hι e he fun m => ?_⟩
    obtain ⟨v', hv'A, h1, _⟩ := automorphism_inv hv
    have hwA := baseRing_of_isTower (by omega : 1 ≤ p) hw
    have hy : IsInDomain (eval ι w e) := eval_mem_disk_of_mem hι hwA he
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have ht : IsInDomain (toValuation p a (ι π) (eval ι w e)) := root_mem_disk hp hπ' hy
    have hzt := eval_iterate hι (p := p) (by omega) hwA a hπ1.le (automorphism_coeff_zero hv) he
    have htb : ∀ m, ‖toValuation p a (ι π) (eval ι w e) m‖ ≤ c := by
      intro m
      rw [← eval_inverse hι (automorphism_coeff_zero hv) hv'A h1 ht]
      exact norm_eval_le (coeff_zero_map ι hι hv'A) hc0 hc1.le (fun m => by rw [← hzt]; exact hz m) m
    rcases eq_or_ne m a with rfl | hm
    · have h2 := htb m
      simp only [toValuation] at h2
      have h3 := norm_root_eq hp hc0 h2
      rw [hι] at h3
      exact h3.trans (le_max_right _ _)
    · have h2 := htb m
      simp only [toValuation, if_neg hm] at h2
      exact h2.trans (le_max_left _ _)

theorem twist_separable {p : ℕ} [Fact p.Prime] {r : ℕ} {W : Fin j → series j E} (h : IsTower p r W) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
      [CharP H p] (ι : E →+* H), iso ι → ∀ e e' : Fin j → H, IsInDomain e → IsInDomain e' →
        eval ι W e = eval ι W e' → e ≠ e' → s₀ ≤ ‖e - e'‖ := by
  have hp := (Fact.out : p.Prime).two_le
  induction h with
  | base v hv =>
    obtain ⟨v', hv'A, h1, _⟩ := automorphism_inv hv
    exact ⟨1, one_pos, fun H _ _ _ _ ι hι e e' he he' hee hne =>
      absurd (eval_injective hι (automorphism_coeff_zero hv) hv'A h1 he he' hee) hne⟩
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨s₀, hs₀, ih⟩ := ih
    refine ⟨min s₀ ‖π‖, lt_min hs₀ (norm_pos_iff.2 hπ0),
      fun H _ _ _ _ ι hι e e' he he' hee hne => ?_⟩
    obtain ⟨v', hv'A, h1, _⟩ := automorphism_inv hv
    have hwA := baseRing_of_isTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    rw [eval_iterate hι (p := p) (by omega) hwA a hπ1.le (automorphism_coeff_zero hv) he,
      eval_iterate hι (p := p) (by omega) hwA a hπ1.le (automorphism_coeff_zero hv) he'] at hee
    have htt := eval_injective hι (automorphism_coeff_zero hv) hv'A h1 (root_mem_disk hp hπ' (eval_mem_disk_of_mem hι hwA he))
      (root_mem_disk hp hπ' (eval_mem_disk_of_mem hι hwA he')) hee
    by_cases hyy : eval ι w e = eval ι w e'
    · exact (min_le_left _ _).trans (ih H ι hι e e' he he' hyy hne)
    · have hya : eval ι w e a ≠ eval ι w e' a := by
        intro hya; apply hyy; funext m
        rcases eq_or_ne m a with rfl | hm
        · exact hya
        · have := congrFun htt m
          simpa only [toValuation, if_neg hm] using this
      have heqa := congrFun htt a
      simp only [toValuation] at heqa
      have h1 := roots_separated heqa hya
      rw [hι] at h1
      have h2 : ‖eval ι w e a - eval ι w e' a‖ ≤ ‖e - e'‖ :=
        norm_eval_sub_eval_le (isIntegral_map ι hι (hwA a).1) he he' (norm_nonneg _)
          (fun m => by simpa using norm_le_pi_norm (e - e') m)
      rw [h1] at h2
      exact (min_le_right _ _).trans h2

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {ι : E →+* H}

lemma automorphism_fiber_subset (hι : iso ι) {v v' : Fin j → series j E} (hv : baseRing v) (hv' : baseRing v')
    (h1 : ∀ m, subst v (v' m) = X m) (z : Fin j → H) : fiber ι v z ⊆ {eval ι v' z} := by
  rintro e ⟨he, hz⟩
  rw [Set.mem_singleton_iff, ← hz, eval_inverse hι hv hv' h1 he]

lemma automorphism_fiber_eq (hι : iso ι) {v v' : Fin j → series j E} (hv : baseRing v) (hv' : baseRing v')
    (h1 : ∀ m, subst v (v' m) = X m) (h2 : ∀ m, subst v' (v m) = X m) {z : Fin j → H}
    (hz : IsInDomain z) : fiber ι v z = {eval ι v' z} := by
  refine (automorphism_fiber_subset hι hv hv' h1 z).antisymm ?_
  rintro e rfl
  exact ⟨eval_mem_disk_of_mem hι hv' hz, eval_inverse hι hv' hv h2 hz⟩

theorem twist_card {p : ℕ} (hp : 2 ≤ p) (hι : iso ι) {r : ℕ} {W : Fin j → series j E}
    (h : IsTower p r W) : ∀ z : Fin j → H, (fiber ι W z).encard ≤ (p ^ r : ℕ) := by
  induction h with
  | base v hv =>
    intro z
    obtain ⟨v', hv'A, h1, _⟩ := automorphism_inv hv
    calc (fiber ι v z).encard ≤ ({eval ι v' z} : Set (Fin j → H)).encard :=
          Set.encard_le_encard (automorphism_fiber_subset hι (automorphism_coeff_zero hv) hv'A h1 z)
      _ = (p ^ 0 : ℕ) := by simp
  | step r w a π v hw _ hπ1 hv ih =>
    intro z
    obtain ⟨v', hv'A, h1, _⟩ := automorphism_inv hv
    have hwA := baseRing_of_isTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have hT : {y : Fin j → H | IsInDomain y ∧ eval ι v (toValuation p a (ι π) y) = z}.encard ≤ ((1 * p : ℕ) : ℕ∞) := by
      refine encard_le_mul (toValuation p a (ι π)) (T := fiber ι v z)
        (by intro y hy; exact ⟨root_mem_disk hp hπ' hy.1, hy.2⟩) ?_ ?_
      · exact (Set.encard_le_encard (automorphism_fiber_subset hι (automorphism_coeff_zero hv) hv'A h1 z)).trans (by simp)
      · intro t _
        refine le_trans (Set.encard_le_encard ?_) (fiber_card_le hp a (ι π) t)
        intro y hy; exact ⟨hy.1.1, hy.2⟩
    calc (fiber ι _ z).encard ≤ ((1 * p : ℕ) : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) := by
          refine encard_le_mul (eval ι w) (T := {y | IsInDomain y ∧ eval ι v (toValuation p a (ι π) y) = z}) ?_ hT ?_
          · intro e he
            refine ⟨eval_mem_disk_of_mem hι hwA he.1, ?_⟩
            rw [← eval_iterate hι (p := p) (by omega) hwA a hπ1.le (automorphism_coeff_zero hv) he.1]; exact he.2
          · intro y _
            refine le_trans (Set.encard_le_encard ?_) (ih y)
            intro e he; exact ⟨he.1.1, he.2⟩
      _ = ((p ^ (r + 1) : ℕ) : ℕ∞) := by push_cast; ring

theorem twist_card_eq {p : ℕ} [Fact p.Prime] [CharP H p] [IsAlgClosed H] (hι : iso ι) {r : ℕ}
    {W : Fin j → series j E} (h : IsTower p r W) :
    ∀ z : Fin j → H, IsInDomain z → (fiber ι W z).encard = (p ^ r : ℕ) := by
  have hp := (Fact.out : p.Prime).two_le
  induction h with
  | base v hv =>
    intro z hz
    obtain ⟨v', hv'A, h1, h2⟩ := automorphism_inv hv
    rw [automorphism_fiber_eq hι (automorphism_coeff_zero hv) hv'A h1 h2 hz]; simp
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro z hz
    obtain ⟨v', hv'A, h1, h2⟩ := automorphism_inv hv
    have hwA := baseRing_of_isTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have hπ0' : ι π ≠ 0 := by rw [← norm_ne_zero_iff, hι]; exact norm_ne_zero_iff.2 hπ0
    have hT : {y : Fin j → H | IsInDomain y ∧ eval ι v (toValuation p a (ι π) y) = z}.encard = ((1 * p : ℕ) : ℕ∞) := by
      refine encard_eq_mul (toValuation p a (ι π)) (T := fiber ι v z)
        (by intro y hy; exact ⟨root_mem_disk hp hπ' hy.1, hy.2⟩) ?_ ?_
      · rw [automorphism_fiber_eq hι (automorphism_coeff_zero hv) hv'A h1 h2 hz]; simp
      · intro t ht
        have : {y ∈ {y : Fin j → H | IsInDomain y ∧ eval ι v (toValuation p a (ι π) y) = z} | toValuation p a (ι π) y = t} =
            {y | IsInDomain y ∧ toValuation p a (ι π) y = t} := by
          ext y
          constructor
          · rintro ⟨⟨hy, _⟩, hyt⟩; exact ⟨hy, hyt⟩
          · rintro ⟨hy, hyt⟩; exact ⟨⟨hy, by rw [hyt]; exact ht.2⟩, hyt⟩
        rw [this, fiber_card_eq a hπ0' hπ' ht.1]
    calc (fiber ι _ z).encard = ((1 * p : ℕ) : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) := by
          refine encard_eq_mul (eval ι w) (T := {y | IsInDomain y ∧ eval ι v (toValuation p a (ι π) y) = z}) ?_ hT ?_
          · intro e he
            refine ⟨eval_mem_disk_of_mem hι hwA he.1, ?_⟩
            rw [← eval_iterate hι (p := p) (by omega) hwA a hπ1.le (automorphism_coeff_zero hv) he.1]; exact he.2
          · intro y hy
            have : {e ∈ fiber ι (fun m => subst w (subst (artinSchreier p a π) (v m))) z | eval ι w e = y} =
                fiber ι w y := by
              ext e
              constructor
              · rintro ⟨⟨he, _⟩, hey⟩; exact ⟨he, hey⟩
              · rintro ⟨he, hey⟩
                refine ⟨⟨he, ?_⟩, hey⟩
                rw [eval_iterate hι (p := p) (by omega) hwA a hπ1.le (automorphism_coeff_zero hv) he, hey]; exact hy.2
            rw [this, ih y hy.1]
      _ = ((p ^ (r + 1) : ℕ) : ℕ∞) := by push_cast; ring

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberPolynomial
