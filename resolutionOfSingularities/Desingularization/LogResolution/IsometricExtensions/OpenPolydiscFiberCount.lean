import Desingularization.LogResolution.IsometricExtensions.OpenPolydiscFiber
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

theorem exists_lt_one_norm_le_of_isArtinSchreierTower {p : ℕ} (hp : 2 ≤ p) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∀ c : ℝ, 0 ≤ c → c < 1 → ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : E →+* H),
        IsIsometric ι → ∀ e : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → (∀ m, ‖evalMapped ι W e m‖ ≤ c) → ∀ m, ‖e m‖ ≤ ρ := by
  induction h with
  | base v hv =>
    intro c hc0 hc1
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    refine ⟨c, hc0, hc1, fun H _ _ _ ι hι e he hz m => ?_⟩
    rw [← evalMapped_evalMapped_of_subst_eq_X hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 he]
    exact norm_evalTsum_le (isIntegralNoConstant_map ι hι hv'A) hc0 hc1.le hz m
  | step r w a π v hw _ hπ1 hv ih =>
    intro c hc0 hc1
    have hc₁0 : 0 ≤ max c (max ‖π‖ (c ^ ((p : ℝ)⁻¹))) := le_max_of_le_left hc0
    have hc₁1 : max c (max ‖π‖ (c ^ ((p : ℝ)⁻¹))) < 1 := max_lt hc1 (max_norm_rpow_inv_lt_one hp hπ1 hc0 hc1)
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ih _ hc₁0 hc₁1
    refine ⟨ρ, hρ0, hρ1, fun H _ _ _ ι hι e he hz => hρ H ι hι e he fun m => ?_⟩
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalMapped ι w e) := inOpenUnitPolydisc_evalMapped hι hwA he
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have ht : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (artinSchreierMap p a (ι π) (evalMapped ι w e)) := inOpenUnitPolydisc_artinSchreierMap hp hπ' hy
    have hzt := evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he
    have htb : ∀ m, ‖artinSchreierMap p a (ι π) (evalMapped ι w e) m‖ ≤ c := by
      intro m
      rw [← evalMapped_evalMapped_of_subst_eq_X hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 ht]
      exact norm_evalTsum_le (isIntegralNoConstant_map ι hι hv'A) hc0 hc1.le (fun m => by rw [← hzt]; exact hz m) m
    rcases eq_or_ne m a with rfl | hm
    · have h2 := htb m
      simp only [artinSchreierMap] at h2
      have h3 := norm_le_max_of_norm_pow_sub_mul_le hp hc0 h2
      rw [hι] at h3
      exact h3.trans (le_max_right _ _)
    · have h2 := htb m
      simp only [artinSchreierMap, if_neg hm] at h2
      exact h2.trans (le_max_left _ _)

theorem exists_pos_le_norm_sub_of_isArtinSchreierTower {p : ℕ} [Fact p.Prime] {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
      [CharP H p] (ι : E →+* H), IsIsometric ι → ∀ e e' : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e' →
        evalMapped ι W e = evalMapped ι W e' → e ≠ e' → s₀ ≤ ‖e - e'‖ := by
  have hp := (Fact.out : p.Prime).two_le
  induction h with
  | base v hv =>
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    exact ⟨1, one_pos, fun H _ _ _ _ ι hι e e' he he' hee hne =>
      absurd (eq_of_evalMapped_eq hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 he he' hee) hne⟩
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨s₀, hs₀, ih⟩ := ih
    refine ⟨min s₀ ‖π‖, lt_min hs₀ (norm_pos_iff.2 hπ0),
      fun H _ _ _ _ ι hι e e' he he' hee hne => ?_⟩
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    rw [evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he,
      evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he'] at hee
    have htt := eq_of_evalMapped_eq hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 (inOpenUnitPolydisc_artinSchreierMap hp hπ' (inOpenUnitPolydisc_evalMapped hι hwA he))
      (inOpenUnitPolydisc_artinSchreierMap hp hπ' (inOpenUnitPolydisc_evalMapped hι hwA he')) hee
    by_cases hyy : evalMapped ι w e = evalMapped ι w e'
    · exact (min_le_left _ _).trans (ih H ι hι e e' he he' hyy hne)
    · have hya : evalMapped ι w e a ≠ evalMapped ι w e' a := by
        intro hya; apply hyy; funext m
        rcases eq_or_ne m a with rfl | hm
        · exact hya
        · have := congrFun htt m
          simpa only [artinSchreierMap, if_neg hm] using this
      have heqa := congrFun htt a
      simp only [artinSchreierMap] at heqa
      have h1 := norm_sub_eq_of_pow_sub_mul_eq heqa hya
      rw [hι] at h1
      have h2 : ‖evalMapped ι w e a - evalMapped ι w e' a‖ ≤ ‖e - e'‖ :=
        norm_evalTsum_sub_evalTsum_le (hasIntegralCoeffs_map ι hι (hwA a).1) he he' (norm_nonneg _)
          (fun m => by simpa using norm_le_pi_norm (e - e') m)
      rw [h1] at h2
      exact (min_le_right _ _).trans h2

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {ι : E →+* H}

lemma fiberInOpenPolydisc_subset_singleton (hι : IsIsometric ι) {v v' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsIntegralNoConstant v) (hv' : IsIntegralNoConstant v')
    (h1 : ∀ m, subst v (v' m) = X m) (z : Fin j → H) : fiberInOpenPolydisc ι v z ⊆ {evalMapped ι v' z} := by
  rintro e ⟨he, hz⟩
  rw [Set.mem_singleton_iff, ← hz, evalMapped_evalMapped_of_subst_eq_X hι hv hv' h1 he]

lemma fiberInOpenPolydisc_eq_singleton_of_inverse (hι : IsIsometric ι) {v v' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsIntegralNoConstant v) (hv' : IsIntegralNoConstant v')
    (h1 : ∀ m, subst v (v' m) = X m) (h2 : ∀ m, subst v' (v m) = X m) {z : Fin j → H}
    (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : fiberInOpenPolydisc ι v z = {evalMapped ι v' z} := by
  refine (fiberInOpenPolydisc_subset_singleton hι hv hv' h1 z).antisymm ?_
  rintro e rfl
  exact ⟨inOpenUnitPolydisc_evalMapped hι hv' hz, evalMapped_evalMapped_of_subst_eq_X hι hv' hv h2 hz⟩

theorem encard_fiberInOpenPolydisc_le_of_isArtinSchreierTower {p : ℕ} (hp : 2 ≤ p) (hι : IsIsometric ι) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E}
    (h : IsArtinSchreierTower p r W) : ∀ z : Fin j → H, (fiberInOpenPolydisc ι W z).encard ≤ (p ^ r : ℕ) := by
  induction h with
  | base v hv =>
    intro z
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    calc (fiberInOpenPolydisc ι v z).encard ≤ ({evalMapped ι v' z} : Set (Fin j → H)).encard :=
          Set.encard_le_encard (fiberInOpenPolydisc_subset_singleton hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 z)
      _ = (p ^ 0 : ℕ) := by simp
  | step r w a π v hw _ hπ1 hv ih =>
    intro z
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have hT : {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}.encard ≤ ((1 * p : ℕ) : ℕ∞) := by
      refine encard_le_mul (artinSchreierMap p a (ι π)) (T := fiberInOpenPolydisc ι v z)
        (fun y (hy : y ∈ {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}) => ⟨inOpenUnitPolydisc_artinSchreierMap hp hπ' hy.1, hy.2⟩) ?_ ?_
      · exact (Set.encard_le_encard (fiberInOpenPolydisc_subset_singleton hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 z)).trans (by simp)
      · intro t _
        refine le_trans (Set.encard_le_encard ?_) (encard_artinSchreierMap_fiber_le hp a (ι π) t)
        intro y hy; exact ⟨hy.1.1, hy.2⟩
    calc (fiberInOpenPolydisc ι _ z).encard ≤ ((1 * p : ℕ) : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) := by
          refine encard_le_mul (evalMapped ι w) (T := {y | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}) ?_ hT ?_
          · intro e he
            refine ⟨inOpenUnitPolydisc_evalMapped hι hwA he.1, ?_⟩
            rw [← evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he.1]; exact he.2
          · intro y _
            refine le_trans (Set.encard_le_encard ?_) (ih y)
            intro e he; exact ⟨he.1.1, he.2⟩
      _ = ((p ^ (r + 1) : ℕ) : ℕ∞) := by push_cast; ring

theorem encard_fiberInOpenPolydisc_eq_of_isArtinSchreierTower {p : ℕ} [Fact p.Prime] [CharP H p] [IsAlgClosed H] (hι : IsIsometric ι) {r : ℕ}
    {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∀ z : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → (fiberInOpenPolydisc ι W z).encard = (p ^ r : ℕ) := by
  have hp := (Fact.out : p.Prime).two_le
  induction h with
  | base v hv =>
    intro z hz
    obtain ⟨v', hv'A, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    rw [fiberInOpenPolydisc_eq_singleton_of_inverse hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 h2 hz]; simp
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro z hz
    obtain ⟨v', hv'A, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have hπ0' : ι π ≠ 0 := by rw [← norm_ne_zero_iff, hι]; exact norm_ne_zero_iff.2 hπ0
    have hT : {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}.encard = ((1 * p : ℕ) : ℕ∞) := by
      refine encard_eq_mul (artinSchreierMap p a (ι π)) (T := fiberInOpenPolydisc ι v z)
        (fun y (hy : y ∈ {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}) => ⟨inOpenUnitPolydisc_artinSchreierMap hp hπ' hy.1, hy.2⟩) ?_ ?_
      · rw [fiberInOpenPolydisc_eq_singleton_of_inverse hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 h2 hz]; simp
      · intro t ht
        have : {y ∈ {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z} | artinSchreierMap p a (ι π) y = t} =
            {y | InOpenUnitPolydisc y ∧ artinSchreierMap p a (ι π) y = t} := by
          ext y
          constructor
          · rintro ⟨⟨hy, _⟩, hyt⟩; exact ⟨hy, hyt⟩
          · rintro ⟨hy, hyt⟩; exact ⟨⟨hy, by rw [hyt]; exact ht.2⟩, hyt⟩
        rw [this, encard_artinSchreierMap_fiber_eq a hπ0' hπ' ht.1]
    calc (fiberInOpenPolydisc ι _ z).encard = ((1 * p : ℕ) : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) := by
          refine encard_eq_mul (evalMapped ι w) (T := {y | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}) ?_ hT ?_
          · intro e he
            refine ⟨inOpenUnitPolydisc_evalMapped hι hwA he.1, ?_⟩
            rw [← evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he.1]; exact he.2
          · intro y hy
            have : {e ∈ fiberInOpenPolydisc ι (fun m => subst w (subst (artinSchreierSubst p a π) (v m))) z | evalMapped ι w e = y} =
                fiberInOpenPolydisc ι w y := by
              ext e
              constructor
              · rintro ⟨⟨he, _⟩, hey⟩; exact ⟨he, hey⟩
              · rintro ⟨he, hey⟩
                refine ⟨⟨he, ?_⟩, hey⟩
                rw [evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he, hey]; exact hy.2
            rw [this, ih y hy.1]
      _ = ((p ^ (r + 1) : ℕ) : ℕ∞) := by push_cast; ring

end
end Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber
