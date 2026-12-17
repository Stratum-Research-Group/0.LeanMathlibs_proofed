import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_le_max (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

def IsUnitBallConvex (Y : Set P) : Prop := ∀ y ∈ Y, ∀ y' ∈ Y, ∀ y'' ∈ Y, ∀ c : P, ‖c‖ ≤ 1 → y + c * (y' - y'') ∈ Y

variable {Y : Set P} {y₀ : P}

noncomputable def radiusAround (Y : Set P) (y₀ : P) : ℝ := ⨆ y : Y, ‖(y : P) - y₀‖

lemma norm_sub_le_radiusAround (hb : ∀ y ∈ Y, ‖y - y₀‖ ≤ 1) {y : P} (hy : y ∈ Y) : ‖y - y₀‖ ≤ radiusAround Y y₀ :=
  le_ciSup (f := fun y : Y => ‖(y : P) - y₀‖) ⟨1, by rintro _ ⟨z, rfl⟩; exact hb z z.2⟩ ⟨y, hy⟩

lemma mem_of_norm_sub_lt_radiusAround (hY : IsUnitBallConvex Y) (hy₀ : y₀ ∈ Y) {z : P} (hz : ‖z - y₀‖ < radiusAround Y y₀) : z ∈ Y := by
  have hne : Nonempty Y := ⟨⟨y₀, hy₀⟩⟩
  obtain ⟨⟨y, hy⟩, hlt⟩ := exists_lt_of_lt_ciSup (f := fun y : Y => ‖(y : P) - y₀‖) hz
  have hd : y - y₀ ≠ 0 := fun h => by
    simp only at hlt
    rw [h, norm_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have := hY y₀ hy₀ y hy y₀ hy₀ ((z - y₀) / (y - y₀)) (by
    rw [norm_div]; exact (div_le_one (norm_pos_iff.2 hd)).2 hlt.le)
  rwa [div_mul_cancel₀ _ hd, add_sub_cancel] at this

lemma mem_of_norm_sub_le_radiusAround (hY : IsUnitBallConvex Y) (hy₀ : y₀ ∈ Y) {y₁ : P} (hy₁ : y₁ ∈ Y)
    (h₁ : ‖y₁ - y₀‖ = radiusAround Y y₀) {z : P} (hz : ‖z - y₀‖ ≤ radiusAround Y y₀) : z ∈ Y := by
  by_cases hd : y₁ - y₀ = 0
  · rw [hd, norm_zero] at h₁
    rw [← h₁] at hz
    have : z = y₀ := sub_eq_zero.1 (norm_le_zero_iff.1 hz)
    rw [this]; exact hy₀
  · have := hY y₀ hy₀ y₁ hy₁ y₀ hy₀ ((z - y₀) / (y₁ - y₀)) (by
      rw [norm_div, h₁]
      rcases (radiusAround_nonneg hz).lt_or_eq with h | h
      · exact (div_le_one h).2 hz
      · rw [← h]; simp)
    rwa [div_mul_cancel₀ _ hd, add_sub_cancel] at this
where radiusAround_nonneg {z : P} (hz : ‖z - y₀‖ ≤ radiusAround Y y₀) : 0 ≤ radiusAround Y y₀ := (norm_nonneg _).trans hz

theorem iInter_nonempty_of_antitone_isUnitBallConvex (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (Y : ℕ → Set P) (hne : ∀ n, (Y n).Nonempty)
    (hdec : ∀ n, Y (n + 1) ⊆ Y n) (hcvx : ∀ n, IsUnitBallConvex (Y n)) (hb : ∀ n, ∀ y ∈ Y n, ‖y‖ ≤ 1) :
    (⋂ n, Y n).Nonempty := by
  have hanti : ∀ n m, n ≤ m → Y m ⊆ Y n := fun n m h => by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact (hdec _).trans ih
  choose y hy using hne
  set r : ℕ → ℝ := fun n => radiusAround (Y n) (y n) with hr
  have hb' : ∀ n, ∀ z ∈ Y n, ‖z - y n‖ ≤ 1 := fun n z hz =>
    (norm_sub_le_max z (y n)).trans (max_le (hb n z hz) (hb n _ (hy n)))
  have hle : ∀ n, ∀ z ∈ Y n, ‖z - y n‖ ≤ r n := fun n z hz => norm_sub_le_radiusAround (hb' n) hz
  have hmono : ∀ n m, n ≤ m → r m ≤ r n := fun n m h => by
    have : Nonempty (Y m) := ⟨⟨y m, hy m⟩⟩
    apply ciSup_le
    rintro ⟨z, hz⟩
    have e : z - y m = (z - y n) - (y m - y n) := by ring
    rw [e]
    exact (norm_sub_le_max _ _).trans
      (max_le (hle n z (hanti n m h hz)) (hle n _ (hanti n m h (hy m))))
  by_cases hB : ∀ n, (∃ y₁ ∈ Y n, ‖y₁ - y n‖ = r n) ∨ ∃ m, n ≤ m ∧ r m < r n
  · obtain ⟨z, hz⟩ := hsph (Set.range fun n => (y n, r n)) (Set.range_nonempty _) (by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      refine ⟨y (max n m), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact hle n _ (hanti n _ (le_max_left n m) (hy _))
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact hle m _ (hanti m _ (le_max_right n m) (hy _)))
    have hzb : ∀ n, ‖z - y n‖ ≤ r n := fun n => by
      have := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    refine ⟨z, Set.mem_iInter.2 fun n => ?_⟩
    rcases hB n with ⟨y₁, hy₁, h₁⟩ | ⟨m, hnm, hlt⟩
    · exact mem_of_norm_sub_le_radiusAround (hcvx n) (hy n) hy₁ h₁ (hzb n)
    · by_cases hatt : ‖y m - y n‖ = r n
      · exact mem_of_norm_sub_le_radiusAround (hcvx n) (hy n) (hanti n m hnm (hy m)) hatt (hzb n)
      · apply mem_of_norm_sub_lt_radiusAround (hcvx n) (hy n)
        have e : z - y n = (z - y m) + (y m - y n) := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((hzb m).trans_lt hlt)
          (lt_of_le_of_ne (hle n _ (hanti n m hnm (hy m))) hatt))
  · push Not at hB
    obtain ⟨n, hnatt, hnst⟩ := hB
    refine ⟨y n, Set.mem_iInter.2 fun m => ?_⟩
    rcases le_total m n with h | h
    · exact hanti m n h (hy n)
    · have hrm : r m = r n := le_antisymm (hmono n m h) (hnst m h)
      apply mem_of_norm_sub_lt_radiusAround (hcvx m) (hy m)
      rw [← norm_neg, neg_sub]
      change ‖y m - y n‖ < r m
      rw [hrm]
      exact lt_of_le_of_ne (hle n _ (hanti n m h (hy m))) (hnatt _ (hanti n m h (hy m)))

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
