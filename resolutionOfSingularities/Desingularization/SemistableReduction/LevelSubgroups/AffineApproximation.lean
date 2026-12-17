import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

theorem sub_mul_add_eq_mul_div_sub {K : Type*} [Field K] (a b x t : K) (hb : b ≠ 0) :
    a - (b * x + t) = b * ((a - t) / b - x) := by
  field_simp; ring

theorem div_sub_div_sub_sum_mul_eq {K : Type*} [Field K] {m : ℕ} (a1 b1 a2 b2 : K) (f1 f2 c : Fin m → K) :
    (a1 / b1 - a2 / b2) - ∑ k, (f1 k / b1 - f2 k / b2) * c k
      = (a1 - ∑ k, f1 k * c k) / b1 - (a2 - ∑ k, f2 k * c k) / b2 := by
  simp only [sub_mul, Finset.sum_sub_distrib, sub_div, Finset.sum_div, div_mul_eq_mul_div]
  ring

theorem closedBall_inter_closedBall_nonempty {K : Type*} [NormedField K] (x1 x2 : K) (r1 r2 : ℝ) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2)
    (h : ‖x1 - x2‖ ≤ max r1 r2) :
    (Metric.closedBall x1 r1 ∩ Metric.closedBall x2 r2).Nonempty := by
  rcases le_total r1 r2 with hr | hr
  · refine ⟨x1, Metric.mem_closedBall_self h1, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]; exact h.trans (max_eq_right hr).le
  · refine ⟨x2, ?_, Metric.mem_closedBall_self h2⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h.trans (max_eq_left hr).le

theorem exists_affine_approx_of_exists_affine_approx_map {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P]
    [IsUltrametricDist Q] (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (m : ℕ) :
    ∀ {ι : Type u} (α : ι → P) (β : ι → Fin m → P) (ρ : ι → ℝ),
      (∃ c : Fin m → Q, ∀ s, ‖i (α s) - ∑ k, i (β s k) * c k‖ ≤ ρ s) →
      ∃ c : Fin m → P, ∀ s, ‖α s - ∑ k, β s k * c k‖ ≤ ρ s := by
  induction m with
  | zero =>
    intro ι α β ρ ⟨c, hc⟩
    refine ⟨fun k => k.elim0, fun s => ?_⟩
    have := hc s
    simpa [hi] using this
  | succ m ih =>
    intro ι α β ρ ⟨c, hc⟩
    have hρ : ∀ s, 0 ≤ ρ s := fun s => (norm_nonneg _).trans (hc s)
    have hQ : ∀ s (hs : β s 0 ≠ 0), ‖(i (α s) - ∑ k : Fin m, i (β s k.succ) * c k.succ) / i (β s 0)
        - c 0‖ ≤ ρ s / ‖β s 0‖ := by
      intro s hs
      have his : i (β s 0) ≠ 0 := (map_ne_zero i).2 hs
      have h := hc s
      rw [Fin.sum_univ_succ, sub_mul_add_eq_mul_div_sub _ _ _ _ his, norm_mul, hi] at h
      rw [le_div_iff₀ (norm_pos_iff.2 hs), mul_comm]; exact h
    let Z := {s : ι // β s 0 = 0}
    let N := {s : ι // β s 0 ≠ 0}
    let α' : Z ⊕ (N × N) → P := Sum.elim (fun s => α s.1)
      (fun p => α p.1.1 / β p.1.1 0 - α p.2.1 / β p.2.1 0)
    let β' : Z ⊕ (N × N) → Fin m → P := Sum.elim (fun s k => β s.1 k.succ)
      (fun p k => β p.1.1 k.succ / β p.1.1 0 - β p.2.1 k.succ / β p.2.1 0)
    let ρ' : Z ⊕ (N × N) → ℝ := Sum.elim (fun s => ρ s.1)
      (fun p => max (ρ p.1.1 / ‖β p.1.1 0‖) (ρ p.2.1 / ‖β p.2.1 0‖))
    obtain ⟨c', hc'⟩ := ih α' β' ρ' ⟨fun k => c k.succ, by
      rintro (s | ⟨s, w⟩)
      · have h := hc s.1
        rw [Fin.sum_univ_succ, s.2, map_zero, zero_mul, zero_add] at h
        exact h
      · show ‖i (α s.1 / β s.1 0 - α w.1 / β w.1 0) - ∑ k : Fin m,
            i (β s.1 k.succ / β s.1 0 - β w.1 k.succ / β w.1 0) * c k.succ‖ ≤ _
        simp only [map_sub, map_div₀]
        rw [div_sub_div_sub_sum_mul_eq (f1 := fun k => i (β s.1 k.succ)) (f2 := fun k => i (β w.1 k.succ))
          (c := fun k => c k.succ)]
        rw [← dist_eq_norm]
        refine (IsUltrametricDist.dist_triangle_max _ (c 0) _).trans (max_le_max ?_ ?_)
        · rw [dist_eq_norm]; exact hQ s.1 s.2
        · rw [dist_eq_norm, norm_sub_rev]; exact hQ w.1 w.2⟩
    let cen : N → P := fun s => (α s.1 - ∑ k : Fin m, β s.1 k.succ * c' k) / β s.1 0
    have hcen : ∀ s w : N, ‖cen s - cen w‖ ≤ max (ρ s.1 / ‖β s.1 0‖) (ρ w.1 / ‖β w.1 0‖) := by
      intro s w
      have h := hc' (Sum.inr (s, w))
      simp only [α', β', ρ', Sum.elim_inr] at h
      rw [div_sub_div_sub_sum_mul_eq (f1 := fun k => β s.1 k.succ) (f2 := fun k => β w.1 k.succ)] at h
      exact h
    obtain ⟨c0, hc0⟩ : ∃ c0 : P, ∀ s : N, ‖c0 - cen s‖ ≤ ρ s.1 / ‖β s.1 0‖ := by
      by_cases hne : Nonempty N
      · obtain ⟨x, hx⟩ := hsph (Set.range fun s : N => (cen s, ρ s.1 / ‖β s.1 0‖))
          (Set.range_nonempty _) (by
            rintro _ ⟨s, rfl⟩ _ ⟨w, rfl⟩
            exact closedBall_inter_closedBall_nonempty _ _ _ _ (div_nonneg (hρ _) (norm_nonneg _))
              (div_nonneg (hρ _) (norm_nonneg _)) (hcen s w))
        refine ⟨x, fun s => ?_⟩
        have := Set.mem_iInter₂.1 hx _ ⟨s, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at this
        exact this
      · exact ⟨0, fun s => (hne ⟨s⟩).elim⟩
    refine ⟨Fin.cons c0 c', fun s => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases hs : β s 0 = 0
    · have h := hc' (Sum.inl ⟨s, hs⟩)
      simp only [α', β', ρ', Sum.elim_inl] at h
      rw [hs, zero_mul, zero_add]; exact h
    · rw [sub_mul_add_eq_mul_div_sub _ _ _ _ hs, norm_mul, norm_sub_rev]
      have h := hc0 ⟨s, hs⟩
      rw [le_div_iff₀ (norm_pos_iff.2 hs), mul_comm] at h
      exact h

end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
