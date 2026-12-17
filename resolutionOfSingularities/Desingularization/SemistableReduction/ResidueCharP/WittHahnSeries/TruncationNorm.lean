import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericalCompletenessDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace SeriesNorm

section
variable {p : ℕ} {e : ℝ} {R : Type u} [Zero R]

theorem coeff_zeroSeries (g : ℝ) : (zeroSeries : TeichmullerSeries p e R).coeff g = 0 := rfl

theorem toHahnSeries_ne_zero {x : TeichmullerSeries p e R} (hx : x ≠ zeroSeries) : x.toH ≠ 0 := fun h => hx (by cases x; cases h; rfl)

theorem coeff_order_ne_zero {x : TeichmullerSeries p e R} (hx : x ≠ zeroSeries) : x.coeff x.order ≠ 0 :=
  fun h => toHahnSeries_ne_zero hx (HahnSeries.coeff_order_eq_zero.1 h)

theorem coeff_eq_zero_of_lt_order {x : TeichmullerSeries p e R} {g : ℝ} (h : g < x.order) : x.coeff g = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order h

theorem order_le_of_coeff_ne_zero {x : TeichmullerSeries p e R} {g : ℝ} (h : x.coeff g ≠ 0) : x.order ≤ g :=
  HahnSeries.order_le_of_coeff_ne_zero h

theorem ne_zeroSeries_of_coeff_ne_zero {x : TeichmullerSeries p e R} {g : ℝ} (h : x.coeff g ≠ 0) : x ≠ zeroSeries :=
  fun hx => h (by rw [hx]; rfl)

theorem coeff_single_same (g : ℝ) (a : R) : (single g a : TeichmullerSeries p e R).coeff g = a :=
  HahnSeries.coeff_single_same g a

theorem coeff_single_of_ne {g h : ℝ} (a : R) (hh : h ≠ g) : (single g a : TeichmullerSeries p e R).coeff h = 0 :=
  HahnSeries.coeff_single_of_ne hh

theorem coeff_trunc_of_lt (x : TeichmullerSeries p e R) {l g : ℝ} (h : g < l) : (trunc x l).coeff g = x.coeff g := by
  simp [trunc, h]

theorem coeff_trunc_of_le (x : TeichmullerSeries p e R) {l g : ℝ} (h : l ≤ g) : (trunc x l).coeff g = 0 := by
  simp [trunc, not_lt.2 h]

end

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.singleMemAndOrderLeadingCoeffMem : SingleMemAndOrderLeadingCoeffMem.{u} := by
  intro p e R _ G A
  refine ⟨fun g hg a ha h => ?_, fun x hx => ⟨(hx _).1, fun hx0 => ⟨(hx _).2 (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_order_ne_zero hx0), Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_order_ne_zero hx0⟩⟩⟩
  by_cases hh : h = g
  · subst hh; rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_same]; exact ⟨ha, fun _ => hg⟩
  · rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_of_ne a hh]; exact ⟨A.zero_mem, fun h0 => absurd rfl h0⟩

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]

theorem zero_eq_zeroSeries : (0 : TeichmullerSeries p e R) = zeroSeries := by
  have h := RingModel.red_teichmullerSeries (e := e) (zeroSeries : TeichmullerSeries p e R)
  have h0 : teichmullerSeries (zeroSeries : TeichmullerSeries p e R) = 0 := by
    apply HahnSeries.ext; funext g; simp [teichmullerSeries, zeroSeries]
  rw [h0, map_zero] at h
  exact h

theorem one_eq_single : (1 : TeichmullerSeries p e R) = single 0 1 := by
  have h := RingModel.red_teichmullerSeries (e := e) (single 0 1 : TeichmullerSeries p e R)
  have h0 : teichmullerSeries (single 0 1 : TeichmullerSeries p e R) = 1 := by
    apply HahnSeries.ext; funext g
    by_cases hg : g = 0
    · subst hg; simp [teichmullerSeries, single]
    · simp [teichmullerSeries, single, HahnSeries.coeff_one, hg]
  rw [h0, map_one] at h
  exact h

theorem coeff_zero (g : ℝ) : (0 : TeichmullerSeries p e R).coeff g = 0 := by rw [zero_eq_zeroSeries]; rfl

theorem coeffEqBelowOfCoeffSubZeroBelow_of_coeffSub (hFD : CoeffSubOfCoeffEqBelow.{u}) : CoeffEqBelowOfCoeffSubZeroBelow.{u} := by
  intro p _ e he R _ _ _ _ x y g H
  by_contra hc
  push Not at hc
  have hwf : ({h | h < g ∧ x.coeff h ≠ y.coeff h} : Set ℝ).IsWF :=
    (x.isWF_support.union y.isWF_support).mono (fun h hh => by
      by_contra hn
      simp only [Set.mem_union, not_or] at hn
      exact hh.2 ((Function.notMem_support.1 hn.1).trans (Function.notMem_support.1 hn.2).symm))
  obtain ⟨h1, hh1⟩ := hc
  have hne : ({h | h < g ∧ x.coeff h ≠ y.coeff h} : Set ℝ).Nonempty := ⟨h1, hh1⟩
  have hm := hwf.min_mem hne
  have hmin : ∀ h < hwf.min hne, x.coeff h = y.coeff h := fun h hh => by
    by_contra hn
    exact hwf.not_lt_min hne (show h ∈ {h | h < g ∧ x.coeff h ≠ y.coeff h} from ⟨hh.trans hm.1, hn⟩) hh
  have := (hFD p e he R x y _ hmin).2
  rw [H _ hm.1] at this
  exact hm.2 (sub_eq_zero.1 this.symm)

end

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]

theorem zero_eq_zeroSeries_of_normedFieldModel : (0 : TeichmullerSeries p e κ) = zeroSeries := zero_eq_zeroSeries

theorem norm_eq_exp_neg_order {z : TeichmullerSeries p e κ} (h : z ≠ 0) : ‖z‖ = Real.exp (-z.order) := by
  rw [NormedFieldModel.norm_def, if_neg h]

theorem norm_le_exp_neg_iff (z : TeichmullerSeries p e κ) (l : ℝ) : ‖z‖ ≤ Real.exp (-l) ↔ ∀ g < l, z.coeff g = 0 := by
  by_cases h : z = 0
  · subst h
    rw [norm_zero]
    exact ⟨fun _ g _ => by rw [zero_eq_zeroSeries_of_normedFieldModel]; rfl, fun _ => (Real.exp_pos _).le⟩
  · have h' : z ≠ zeroSeries := by rwa [← zero_eq_zeroSeries_of_normedFieldModel]
    rw [norm_eq_exp_neg_order h, Real.exp_le_exp, neg_le_neg_iff]
    refine ⟨fun hl g hg => coeff_eq_zero_of_lt_order (hg.trans_le hl), fun H => ?_⟩
    by_contra hc
    exact coeff_order_ne_zero h' (H _ (not_le.1 hc))

theorem norm_lt_exp_neg_iff (z : TeichmullerSeries p e κ) (l : ℝ) : ‖z‖ < Real.exp (-l) ↔ ∀ g ≤ l, z.coeff g = 0 := by
  by_cases h : z = 0
  · subst h
    rw [norm_zero]
    exact ⟨fun _ g _ => by rw [zero_eq_zeroSeries_of_normedFieldModel]; rfl, fun _ => Real.exp_pos _⟩
  · have h' : z ≠ zeroSeries := by rwa [← zero_eq_zeroSeries_of_normedFieldModel]
    rw [norm_eq_exp_neg_order h, Real.exp_lt_exp, neg_lt_neg_iff]
    refine ⟨fun hl g hg => coeff_eq_zero_of_lt_order (hg.trans_lt hl), fun H => ?_⟩
    by_contra hc
    exact coeff_order_ne_zero h' (H _ (not_lt.1 hc))

theorem norm_sub_le_exp_neg_iff (hFD : CoeffSubOfCoeffEqBelow.{u}) (he : 0 < e) (x y : TeichmullerSeries p e κ) (l : ℝ) :
    ‖x - y‖ ≤ Real.exp (-l) ↔ ∀ g < l, x.coeff g = y.coeff g := by
  rw [norm_le_exp_neg_iff]
  exact ⟨fun H => coeffEqBelowOfCoeffSubZeroBelow_of_coeffSub hFD p e he κ x y l H, fun H => (hFD p e he κ x y l H).1⟩

theorem norm_sub_lt_exp_neg_iff (hFD : CoeffSubOfCoeffEqBelow.{u}) (he : 0 < e) (x y : TeichmullerSeries p e κ) (l : ℝ) :
    ‖x - y‖ < Real.exp (-l) ↔ ∀ g ≤ l, x.coeff g = y.coeff g := by
  rw [norm_lt_exp_neg_iff]
  constructor
  · intro H
    have h1 := coeffEqBelowOfCoeffSubZeroBelow_of_coeffSub hFD p e he κ x y l (fun g hg => H g hg.le)
    intro g hg
    rcases hg.lt_or_eq with hg | rfl
    · exact h1 g hg
    · have := (hFD p e he κ x y g h1).2
      rw [H g le_rfl] at this
      exact sub_eq_zero.1 this.symm
  · intro H g hg
    have h1 := hFD p e he κ x y l (fun g hg => H g hg.le)
    rcases hg.lt_or_eq with hg | rfl
    · exact h1.1 g hg
    · rw [h1.2, H g le_rfl, sub_self]

end

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.normSubLeIffTruncEq_of_coeffSub (hFD : CoeffSubOfCoeffEqBelow.{u}) : NormSubLeIffTruncEq.{u} := by
  intro p _ e he κ _ _ _ _ x y l
  exact ⟨(Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_le_exp_neg_iff hFD he _ _ _).2 fun g hg => (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_lt x hg).symm, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_le_exp_neg_iff hFD he x y l,
    Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_lt_exp_neg_iff hFD he x y l⟩

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.normMapEqAndMapSingle : NormMapEqAndMapSingle.{u} := by
  intro p _ e he κ κ' _ _ _ _ _ _ _ _ f
  refine ⟨fun x => ?_, fun g a => ext fun h => ?_⟩
  · by_cases hx : x = 0
    · have : map f x = 0 := by
        rw [hx, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.zero_eq_zeroSeries_of_normedFieldModel, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.zero_eq_zeroSeries_of_normedFieldModel]; exact ext fun g => by rw [coeff_map]; exact map_zero f
      rw [this, hx, norm_zero, norm_zero]
    · have hx' : x ≠ zeroSeries := by rwa [← Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.zero_eq_zeroSeries_of_normedFieldModel]
      have h1 : (map f x).coeff x.order ≠ 0 := by
        rw [coeff_map]; exact (map_ne_zero f).2 (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_order_ne_zero hx')
      have hm' : map f x ≠ zeroSeries := Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.ne_zeroSeries_of_coeff_ne_zero h1
      have hm : map f x ≠ 0 := by rwa [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.zero_eq_zeroSeries_of_normedFieldModel]
      have h2 : x.coeff (map f x).order ≠ 0 := fun h0 => Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_order_ne_zero hm' (by rw [coeff_map, h0, map_zero])
      rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_eq_exp_neg_order hx, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_eq_exp_neg_order hm, le_antisymm (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.order_le_of_coeff_ne_zero h1) (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.order_le_of_coeff_ne_zero h2)]
  · rw [coeff_map]
    by_cases hh : h = g
    · subst hh; rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_same, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_same]
    · rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_of_ne _ hh, Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_of_ne _ hh, map_zero]

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.existsNearestTruncOfNotMem_of_coeffSub (hFD : CoeffSubOfCoeffEqBelow.{u}) : ExistsNearestTruncOfNotMem.{u} := by
  intro p _ e he κ _ _ _ _ A b hb
  have hne : ({g | b.coeff g ∉ A} : Set ℝ).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    refine hb fun g => ⟨?_, fun _ => AddSubgroup.mem_top g⟩
    by_contra hg
    exact (Set.eq_empty_iff_forall_notMem.1 hc g) hg
  have hwf : ({g | b.coeff g ∉ A} : Set ℝ).IsWF :=
    b.isWF_support.mono fun g hg h0 => hg (by rw [show b.coeff g = 0 from h0]; exact A.zero_mem)
  have hl : b.coeff (hwf.min hne) ∉ A := hwf.min_mem hne
  have hlt : ∀ g < hwf.min hne, b.coeff g ∈ A := fun g hg => by
    by_contra hn
    exact hwf.not_lt_min hne (show g ∈ {g | b.coeff g ∉ A} from hn) hg
  refine ⟨hwf.min hne, hl, hlt, fun g => ⟨?_, fun _ => AddSubgroup.mem_top g⟩, ?_, fun c hc => ?_⟩
  · rcases lt_or_ge g (hwf.min hne) with hg | hg
    · rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_lt b hg]; exact hlt g hg
    · rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_le b hg]; exact A.zero_mem
  · refine le_antisymm ((Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_le_exp_neg_iff hFD he _ _ _).2 fun g hg => (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_lt b hg).symm)
      (not_lt.1 fun h => ?_)
    have := (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_lt_exp_neg_iff hFD he _ _ _).1 h _ le_rfl
    rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_le b le_rfl] at this
    exact hl (by rw [this]; exact A.zero_mem)
  · refine not_lt.1 fun h => ?_
    have := (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.norm_sub_lt_exp_neg_iff hFD he _ _ _).1 h _ le_rfl
    exact hl (by rw [this]; exact (hc _).1)

end SeriesNorm
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
