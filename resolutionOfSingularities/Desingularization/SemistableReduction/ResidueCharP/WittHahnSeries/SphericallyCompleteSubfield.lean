import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.CoeffSupportSubring

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace SeriesNorm

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.subfieldSphericallyComplete_of_sphericallyComplete (hF2 : SphericallyCompleteOfField.{u}) (hCoeffSubOfCoeffEqBelow : CoeffSubOfCoeffEqBelow.{u}) (hU : IsUltrametricDistOfField.{u}) (hOC : SphericallyCompleteOpenOfClosed.{u}) : SubfieldSphericallyComplete.{u} := by
  intro p _ e he κ _ _ _ _ G A S hS
  have := hU p e he κ
  have : IsUltrametricDist S := ⟨fun x y z => dist_triangle_max (x : TeichmullerSeries p e κ) y z⟩
  have hmem : ∀ y : TeichmullerSeries p e κ, y ∈ S ↔ y ∈ coeffSupportSet G A.toSubring := fun y => by rw [← hS]; rfl
  have hc : SphericallyComplete S := by
    intro T hT hpair
    obtain ⟨w, hw⟩ := hF2 p e he κ ((fun a : S × ℝ => ((a.1 : TeichmullerSeries p e κ), a.2)) '' T) (hT.image _) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨z, hz1, hz2⟩ := hpair a ha b hb
      exact ⟨z, hz1, hz2⟩)
    have hw' : ∀ a ∈ T, ‖w - a.1‖ ≤ a.2 := fun a ha => by
      have := Set.mem_iInter₂.1 hw _ ⟨a, ha, rfl⟩
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    by_cases hwS : w ∈ S
    · exact ⟨⟨w, hwS⟩, Set.mem_iInter₂.2 fun a ha => by
        rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]; exact hw' a ha⟩
    · obtain ⟨l, hbad, hcut⟩ := Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.exists_trunc_mem_coeffSupportSet_of_not_mem (fun h => hwS ((hmem _).2 h))
      refine ⟨⟨trunc w l, (hmem _).2 hcut⟩, Set.mem_iInter₂.2 fun a ha => ?_⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      have h1 : Real.exp (-l) ≤ ‖w - a.1‖ := not_lt.1 fun h => hbad (by
        rw [(Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_lt_exp_neg_iff hCoeffSubOfCoeffEqBelow he _ _ _).1 h l le_rfl]; exact (hmem _).1 a.1.2 l)
      have h2 : ‖w - trunc w l‖ ≤ Real.exp (-l) :=
        (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_le_exp_neg_iff hCoeffSubOfCoeffEqBelow he _ _ _).2 fun g hg => (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_lt w hg).symm
      calc ‖trunc w l - a.1‖ = ‖(w - a.1) + (trunc w l - w)‖ := by congr 1; abel
        _ ≤ max ‖w - a.1‖ ‖trunc w l - w‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ a.2 := max_le (hw' a ha) (by rw [norm_sub_rev]; exact h2.trans (h1.trans (hw' a ha)))
  exact ⟨hc, hOC S hc⟩

end SeriesNorm
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
