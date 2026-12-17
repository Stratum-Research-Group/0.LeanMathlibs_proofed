import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TrivialPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.GaussLifts
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.HasLogRegularGaussCenters

universe u

theorem keptModel_of_keptIdealIsStable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
    (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hChF : ChainProperties k)
    (hChartFromBlowup : ChartFromBlowup k) (hMA : ExistsStableIdealOfDominatedBlowupChartPoint k) (hRS : RegularChartLogCoord k) : StableModelOfPreservedChart k := by
  intro A s η R l p C hs hηR hcn hw hπR hCden hCmon hpx hkept
  have hXv : IsNormalSeparatedVariety A.F.X := A.F.var
  have hXm : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenIn A.F.X A.F.X := isOpenIn_self hXv
  obtain ⟨hRW, hcen⟩ := hcn
  have hWm : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hXm hs.1
  obtain ⟨hWv, hWinv, -, hWq, -, -⟩ := hM.var hWm
  have hRW' := hRW
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hRW'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  obtain ⟨O, hOch, -, hRO, -⟩ := hWinv R hRW
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hRpt : IsPoint R := ⟨O, hOch, hRO⟩
  have hpR : p ∈ R := by
    have h1 : p ∈ A.boundaryIdeal R := by
      rw [hπR]
      exact Submodule.subset_span rfl
    exact (hI.at_pt (isOpenIn_self hWv) hWq.1 hRW).1 h1
  have hp0 : p ≠ 0 := by
    obtain ⟨a, hu⟩ := hCmon
    intro h
    apply hu.2.1
    rw [h, zero_div]
  have hpU : IsUnitIn η.R p := ⟨by rw [hηR]; trivial, hp0, by rw [hηR]; trivial⟩
  have hloc : ∀ f ∈ η.R, ∃ b ∈ R, IsUnitIn η.R b ∧ f * b ∈ R := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hOch.2.1 f
    refine ⟨b, hOR hb, ⟨by rw [hηR]; trivial, hb0, by rw [hηR]; trivial⟩, ?_⟩
    rw [div_mul_cancel₀ a hb0]
    exact hOR ha
  have hInv : IsStable A.c A.F.X s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqv := (hChF.isEquivariant_and_blowup_of_isStable A.c hXv A.F.inv hInv).2
  have hpMono : p ∈ monomials A.boundaryIdeal R := ⟨hpR, hp0, by rw [hπR]; exact spanIn_subset_radicalIn hpR⟩
  have hMem : ∀ q ∈ l, IsMember A.c R q := by
    obtain ⟨l', rfl, hl'⟩ := hw
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl rfl
    · obtain ⟨m, hm, hqm⟩ := exists_mem_of_forall₂_of_mem_right hl' hq
      exact Or.inr ⟨m, hm, hqm⟩
  have hP' : ∀ q ∈ trivialPresentation k A.K :: l,
      Preserves q.τ (R : Set A.K) ∧ IsUnitMultiple (R : Set A.K) q.τ p ∧ C.PreservesRingAndMonomials q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨preserves_expansion_trivialPresentation_of_zero_mem R.zero_mem, isUnitMultiple_expansion_trivialPresentation R p, kept_trivialPresentation C⟩
    · have hk : Preserves q.τ (R : Set A.K) := hEqv R hRW q (hMem q hq)
      refine ⟨hk, ?_, hkept q hq⟩
      exact (hChF.mono_eqv A.c hXm hXo A.F.inv R hRpt ⟨R₁, hR₁, hd1⟩ q (hMem q hq) hk).2 p hpMono
  obtain ⟨T, s', z, j, C', hTf, hTR, hjT, hj0, ⟨N, hpN⟩, hkeepT, rfl, hzs, rfl, -, -, -, -, -, -,
      hmonz⟩ :=
    hChartFromBlowup η η R (trivialPresentation k A.K :: l) (trivialPresentation k A.K) C p hRpt hcen hpU hloc (by simp) hP' hηR
      (fun f _ => (gauss_trivialPresentation_apply η f).symm) hCden hpR hCmon hpx
  have hdomz : Dominates C'.R R := dominates_of_le_of_center (le_of_mem_spec_blowupChart hB hzs) hcen C'.cen
  obtain ⟨I, hIst, hzI⟩ := hMA A s R C'.R l T j p hs hRW hw hTf hTR hπR
    ⟨N, Submodule.subset_span hpN⟩ (fun q hq => hkeepT q (List.mem_cons_of_mem _ hq)) hjT hj0
    hzs hdomz
  have hzloc : IsLocalSubalgebra C'.R := hPt.cen_loc C'.cen
  have hπz : A.boundaryIdeal C'.R = spanIn C'.R {p} := by
    show pullback A.F.X A.F.π C'.R = spanIn C'.R {p}
    rw [hI.pull_at hXv hR₁ hzloc (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.dominates_trans hdomz hd1),
      ← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hdomz.1, ← hI.pull_at hXv hR₁ hRloc hd1]
    have h2 : pullback A.F.X A.F.π R = spanIn R {p} := hπR
    rw [h2, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hdomz.1]
  have hrad : radicalIn C'.R (A.boundaryIdeal C'.R) = radicalIn C'.R {∏ i, C'.x i} := by
    rw [hπz, radicalIn_spanIn]
    exact radicalIn_eq_radicalIn_prod_coordinates hRS C' (le_of_mem_spec_blowupChart hB hzs hpR) hp0 hmonz
  obtain ⟨L, -⟩ := hRS.toLog C' (A.boundaryIdeal C'.R) hrad
  exact ⟨I, hIst, C'.R, ⟨hzI, C'.cen⟩, ⟨L⟩, hdomz⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
