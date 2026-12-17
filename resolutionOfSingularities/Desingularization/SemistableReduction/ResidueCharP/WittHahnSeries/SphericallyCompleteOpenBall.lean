import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericalCompletenessDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem sphericallyCompleteOpenOfClosed : SphericallyCompleteOpenOfClosed.{u} := by
  intro F _ _ hF S hne hpos hS
  by_cases hmin : ∃ a ∈ S, ∀ b ∈ S, a.2 ≤ b.2
  · obtain ⟨a, ha, hab⟩ := hmin
    refine ⟨a.1, Set.mem_iInter₂.2 fun b hb => ?_⟩
    obtain ⟨c, hca, hcb⟩ := hS a ha b hb
    rw [Metric.mem_ball] at hca hcb ⊢
    refine (dist_triangle_max a.1 c b.1).trans_lt (max_lt ?_ hcb)
    rw [dist_comm]
    exact hca.trans_le (hab b hb)
  · push Not at hmin
    obtain ⟨x, hx⟩ := hF S hne fun a ha b hb => by
      obtain ⟨c, hca, hcb⟩ := hS a ha b hb
      exact ⟨c, Metric.ball_subset_closedBall hca, Metric.ball_subset_closedBall hcb⟩
    refine ⟨x, Set.mem_iInter₂.2 fun a ha => ?_⟩
    obtain ⟨b, hb, hba⟩ := hmin a ha
    obtain ⟨c, hca, hcb⟩ := hS a ha b hb
    have hxb := Set.mem_iInter₂.1 hx b hb
    rw [Metric.mem_closedBall] at hxb
    rw [Metric.mem_ball] at hca hcb ⊢
    refine (dist_triangle_max x b.1 a.1).trans_lt (max_lt (hxb.trans_lt hba) ?_)
    refine (dist_triangle_max b.1 c a.1).trans_lt (max_lt ?_ hca)
    rw [dist_comm]
    exact hcb.trans hba

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
