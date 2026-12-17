import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TruncationNorm

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace SeriesNorm

section
variable {p : ℕ} {e : ℝ} {R : Type u} [CommRing R]

theorem exists_trunc_mem_coeffSupportSet_of_not_mem {G : AddSubgroup ℝ} {A : Subring R} {w : TeichmullerSeries p e R} (hw : w ∉ coeffSupportSet G A) :
    ∃ l : ℝ, ¬ (w.coeff l ∈ A ∧ (w.coeff l ≠ 0 → l ∈ G)) ∧ trunc w l ∈ coeffSupportSet G A := by
  have hne : ({g | ¬ (w.coeff g ∈ A ∧ (w.coeff g ≠ 0 → g ∈ G))} : Set ℝ).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    refine hw fun g => ?_
    by_contra hg
    exact (Set.eq_empty_iff_forall_notMem.1 hc g) hg
  have hwf : ({g | ¬ (w.coeff g ∈ A ∧ (w.coeff g ≠ 0 → g ∈ G))} : Set ℝ).IsWF :=
    w.isWF_support.mono fun g hg h0 => hg (by
      rw [show w.coeff g = 0 from h0]; exact ⟨A.zero_mem, fun h => absurd rfl h⟩)
  refine ⟨hwf.min hne, hwf.min_mem hne, fun g => ?_⟩
  rcases lt_or_ge g (hwf.min hne) with hg | hg
  · rw [coeff_trunc_of_lt w hg]
    by_contra hn
    exact hwf.not_lt_min hne (show g ∈ {g | ¬ (w.coeff g ∈ A ∧ (w.coeff g ≠ 0 → g ∈ G))} from hn) hg
  · rw [coeff_trunc_of_le w hg]; exact ⟨A.zero_mem, fun h => absurd rfl h⟩

end

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.existsSubringCoeffSupportSet_of_mapIsRingHom (h2 : MapIsRingHom.{u}) (h2i : MapInjectiveOfInjective.{u}) (hS : SupportAddNegMulSubset.{u}) (hM : RingModelExists.{u}) : ExistsSubringCoeffSupportSet.{u} := by
  intro p _ e he R _ _ _ _ G A heG hA
  have : CharP A p := (RingHom.charP_iff A.subtype Subtype.val_injective p).2 inferInstance
  have hb : Function.Bijective (frobenius R p) := PerfectRing.bijective_frobenius
  have : PerfectRing A p := ⟨⟨fun a b hab => Subtype.ext (hb.1 (by
      have := congrArg Subtype.val hab
      simpa [frobenius_def] using this)), fun a => by
      obtain ⟨b, hbA, hba⟩ := hA a a.2
      exact ⟨⟨b, hbA⟩, Subtype.ext (by simpa [frobenius_def] using hba)⟩⟩⟩
  obtain ⟨m⟩ := hM p e he A
  letI := m
  obtain ⟨hadd, hmul, hone, hzero⟩ := h2 p e he A R A.subtype
  have hI := (h2i p e A R A.subtype Subtype.val_injective).2
  have key : ∀ y : TeichmullerSeries p e R, (∃ x : TeichmullerSeries p e A, map A.subtype x = y) ↔ ∀ g, y.coeff g ∈ A := fun y => by
    rw [hI y, Subring.range_subtype]
  have hG : ∀ (h : ℝ) (n : ℕ), h ∈ G → h + n * e ∈ G := fun h n hh =>
    G.add_mem hh (by simpa using G.nsmul_mem heG n)
  have mem : ∀ y : TeichmullerSeries p e R, y ∈ coeffSupportSet G A ↔ (∃ x : TeichmullerSeries p e A, map A.subtype x = y) ∧ ∀ g ∈ y.support, g ∈ G := fun y => by
    rw [key]; exact forall_and
  refine ⟨{ carrier := coeffSupportSet G A, mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    obtain ⟨⟨x', rfl⟩, hxG⟩ := (mem x).1 hx
    obtain ⟨⟨y', rfl⟩, hyG⟩ := (mem y).1 hy
    refine (mem _).2 ⟨⟨x' * y', hmul x' y'⟩, fun g hg => ?_⟩
    obtain ⟨h, hh, h', hh', n, rfl⟩ := (hS p e he R _ _).2.2 g hg
    exact hG _ n (G.add_mem (hxG h hh) (hyG h' hh'))
  · refine (mem _).2 ⟨⟨1, hone⟩, fun g hg => ?_⟩
    by_cases h0 : g = 0
    · rw [h0]; exact G.zero_mem
    · exact absurd (by rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.one_eq_single]; exact Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_single_of_ne _ h0) hg
  · intro x y hx hy
    obtain ⟨⟨x', rfl⟩, hxG⟩ := (mem x).1 hx
    obtain ⟨⟨y', rfl⟩, hyG⟩ := (mem y).1 hy
    refine (mem _).2 ⟨⟨x' + y', hadd x' y'⟩, fun g hg => ?_⟩
    obtain ⟨h, hh, n, rfl⟩ := (hS p e he R _ _).1 g hg
    exact hG _ n (hh.elim (hxG h) (hyG h))
  · exact (mem _).2 ⟨⟨0, hzero⟩, fun g hg => absurd (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_zero g) hg⟩
  · intro x hx
    obtain ⟨⟨x', rfl⟩, hxG⟩ := (mem x).1 hx
    refine (mem _).2 ⟨⟨-x', eq_neg_of_add_eq_zero_left (by rw [← hadd, neg_add_cancel, hzero])⟩, fun g hg => ?_⟩
    obtain ⟨h, hh, n, rfl⟩ := (hS p e he R _ (map A.subtype x')).2.1 g hg
    exact hG _ n (hxG h hh)

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.existsSubfieldCoeffSupportSet_of_existsSubring (hSR : ExistsSubringCoeffSupportSet.{u}) (hFD : CoeffSubOfCoeffEqBelow.{u}) (hML : CoeffMulOfCoeffZeroBelow.{u}) : ExistsSubfieldCoeffSupportSet.{u} := by
  intro p _ e he κ _ _ _ _ G A heG hA
  obtain ⟨S, hS⟩ := hSR p e he κ G A.toSubring heG hA
  refine ⟨{ S with inv_mem' := ?_ }, hS⟩
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact S.zero_mem
  by_contra hw
  have hmem : ∀ y : TeichmullerSeries p e κ, y ∈ S ↔ y ∈ coeffSupportSet G A.toSubring := fun y => by rw [← hS]; rfl
  obtain ⟨l, hbad, hc⟩ := Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.exists_trunc_mem_coeffSupportSet_of_not_mem (fun h => hw ((hmem _).2 h))
  have hx' : x ≠ zeroSeries := by rwa [← Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.zero_eq_zeroSeries_of_normedFieldModel]
  have hxs := (hmem x).1 hx
  have hd := hFD p e he κ x⁻¹ (trunc x⁻¹ l) l (fun g hg => (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_lt _ hg).symm)
  rw [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_trunc_of_le _ le_rfl, sub_zero] at hd
  have hm := (hML p e he κ x (x⁻¹ - trunc x⁻¹ l) x.order l (fun h hh => Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_eq_zero_of_lt_order hh) hd.1).2
  rw [hd.2] at hm
  have hprod : x * (x⁻¹ - trunc x⁻¹ l) ∈ S := by
    rw [mul_sub, mul_inv_cancel₀ hx0]
    exact S.sub_mem S.one_mem (S.mul_mem hx ((hmem _).2 hc))
  have hp := (hmem _).1 hprod (x.order + l)
  rw [hm] at hp
  have hlc : x.coeff x.order ≠ 0 := Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesNorm.coeff_order_ne_zero hx'
  refine hbad ⟨?_, fun hne => ?_⟩
  · have : (x.coeff x.order)⁻¹ * (x.coeff x.order * x⁻¹.coeff l) ∈ A := A.mul_mem (A.inv_mem (hxs _).1) hp.1
    rwa [inv_mul_cancel_left₀ hlc] at this
  · have h1 := hp.2 (mul_ne_zero hlc hne)
    have h2 := G.sub_mem h1 ((hxs _).2 hlc)
    rwa [add_sub_cancel_left] at h2

end SeriesNorm
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
