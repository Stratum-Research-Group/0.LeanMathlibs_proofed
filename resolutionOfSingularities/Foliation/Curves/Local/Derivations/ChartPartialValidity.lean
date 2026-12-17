import Foliation.Curves.Local.Derivations.ChartRingDependence

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def TowerChart.DataValidAt (c : TowerChart F T) (p : T.Index) : Prop :=
  (c.center p ∈ T.stageField F p.1 ∧ c.radius p ∈ divisibleValueGroup K ∧ ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p)) ∧
    c.radius p ∈ c.lattice ∧ c.center p ∈ c.ringLocalizedMonomial p.1.val

theorem TowerChart.isChart_of_dataValidAt (c : TowerChart F T) (hb : c.IsBaseChart) (h : ∀ p, c.DataValidAt p) : c.IsTowerChart :=
  ⟨hb, fun j t => (h ⟨j, t⟩).1, fun p => (h p).2.1, fun p => (h p).2.2⟩

theorem TowerChart.dataValidAt_of_isChart {c : TowerChart F T} (hc : c.IsTowerChart) (p : T.Index) : c.DataValidAt p :=
  ⟨hc.isBlockData p.1 p.2, hc.radius_mem_lattice p, hc.center_mem p⟩

theorem BaseChart.exists_mem_Lat_lt {b : BaseChart F} (hb : b.IsBaseChart) (hr : 0 < F.valueRank) (v : ℝ) :
    ∃ ρ ∈ b.lattice, ρ < v := by
  set g := b.exponent ⟨0, hr⟩
  have hg : 0 < g := hb.exponent_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt (|v| / g)
  refine ⟨(-(n : ℤ)) • g, AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self _)) _, ?_⟩
  rw [zsmul_eq_mul]
  have h1 : |v| < n * g := by rwa [div_lt_iff₀ hg] at hn
  push_cast
  have := neg_abs_le v
  linarith

theorem TowerChart.R_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed_of_dataValidAt_lt (h : IsStandardFramedSetup K F) (hD1 : ValueGroupAndRankBounds K F) (hL7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F)
    (c : TowerChart F T) (hb : c.IsBaseChart) (j : ℕ) (hj : j ≤ T.numBlocks)
    (hok : ∀ p : T.Index, p.1.val < j → c.DataValidAt p) :
    (c.stageRing j : Set Ω) ⊆ normLeOneIn (T.stageField F j) ∧ IsDominatedHenselianSubring (c.stageRing j) ∧ IsIntegrallyClosed (c.stageRing j) := by
  classical
  have hF := h.2
  have hr : 0 < F.valueRank := hD1.2.2.1
  choose ρd hρd hρdlt using fun p : T.Index => BaseChart.exists_mem_Lat_lt hb hr (addValReal (T.elemAt p))
  let c' : TowerChart F T :=
    { toBaseChart := c.toBaseChart
      center := fun p => if p.1.val < j then c.center p else 0
      radius := fun p => if p.1.val < j then c.radius p else ρd p }
  have hagree : ∀ p : T.Index, p.1.val < j → c.center p = c'.center p ∧ c.radius p = c'.radius p := by
    intro p hp; simp [c', hp]
  have hR : ∀ i ≤ j, c.stageRing i = c'.stageRing i := c.R_eq_of_data_eq_lt c' rfl j hagree
  have hc' : c'.IsTowerChart := by
    refine c'.isChart_of_dataValidAt hb fun p => ?_
    by_cases hp : p.1.val < j
    · obtain ⟨h1, h2, h3⟩ := hok p hp
      refine ⟨?_, ?_, ?_⟩
      · simpa [c', hp] using h1
      · simpa [c', hp] using h2
      · have : c'.center p = c.center p := by simp [c', hp]
        rw [this]
        obtain ⟨n, hn⟩ := h3
        refine ⟨n, ?_⟩
        rw [← hR _ hp.le]
        exact hn
    · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [c', hp, if_false]; exact (T.stageField F p.1).zero_mem
      · simp only [c', hp, if_false]; exact BaseChart.lat_le_divisibleValueGroup hb (hρd p)
      · simp only [c', hp, if_false, sub_zero]
        by_cases hy : T.elemAt p = 0
        · rw [hy, nu_zero']; exact EReal.coe_lt_top _
        · rw [nu_of_ne hy]; exact EReal.coe_lt_coe_iff.2 (hρdlt p)
      · simp only [c', hp, if_false]; exact hρd p
      · simp only [c', hp, if_false]; exact ⟨0, by simp⟩
  have H := (hL7 T hT c' hc').2 j hj
  rw [hR j le_rfl]
  exact ⟨H.1, H.2.1, H.2.2.2.2.2.2.1⟩

end

end Foliation.Curves.Local.Derivations
