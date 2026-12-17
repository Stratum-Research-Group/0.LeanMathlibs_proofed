import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerSeriesModel

open scoped Pointwise

namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries

theorem isWF_add_and_finite_antidiagonal : IsWFAddAndFiniteAntidiagonal := by
  intro S T hS hT
  refine ⟨(hS.isPWO.add hT.isPWO).isWF, fun g => ?_⟩
  exact Set.AddAntidiagonal.finite_of_isWF hS hT g

theorem isWF_addSubmonoid_closure : IsWFAddSubmonoidClosure := by
  intro S hS hpos
  refine ⟨(Set.IsPWO.addSubmonoid_closure (fun x hx => (hpos x hx).le) hS.isPWO).isWF, fun g => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine (Set.finite_singleton 0).subset ?_
    rintro n ⟨l, rfl, hl, -⟩
    rcases l with _ | ⟨a, l⟩
    · simp
    · exact absurd (hl a (by simp)) (by simp)
  · set m := hS.min hne with hm
    have hm0 : 0 < m := hpos m (hS.min_mem hne)
    refine (Set.finite_Iic ⌈g / m⌉₊).subset ?_
    rintro n ⟨l, rfl, hl, rfl⟩
    have h1 : l.length • m ≤ l.sum :=
      List.card_nsmul_le_sum l m (fun x hx => hS.min_le hne (hl x hx))
    rw [nsmul_eq_mul] at h1
    have h2 : (l.length : ℝ) ≤ l.sum / m := (le_div_iff₀ hm0).2 h1
    exact Nat.cast_le.1 (h2.trans (Nat.le_ceil _))

end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries
