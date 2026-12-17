import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TrivialPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GaussExtensionPushData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.HasGoodCenterAtGaussPoints
universe u

theorem existsGoodModelOfInvariantChart {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hPt : ValuationPointProperties vk) (hM : ModelProperties vk) (hChF : ChainProperties vk)
    (hChartFromBlowup : ChartFromBlowup vk) (hMA : PreservedIdealFromStableIdeal vk) (hRS : SemistableChartLogCoordinates vk) : ExistsGoodModelOfInvariantChart vk := by
  intro A s η R l p C hs hηR hcn hw hπR hCden hCmon hpx hCs hkept
  have hlev : ∃ K₀ : Subfield A.K, IsFieldOfDefinition vk K₀ := A.c.tor.lev.imp fun _ h => h.1
  have hXv : IsSeparatedVariety A.F.X := A.F.var
  have hXm : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenSubspace A.F.X A.F.X := isOpenSubspace_self hXv
  obtain ⟨hRW, hcen⟩ := hcn
  have hWm : A.F.IsAdmissibleBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hXm hs.1
  obtain ⟨hWv, hWinv, -, hWq, -, -⟩ := hM.var hWm
  have hRW' := hRW
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hRW'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  obtain ⟨O, hOch, -, hRO, -⟩ := hWinv R hRW
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hRpt : IsPoint R := ⟨O, hOch, hRO⟩
  have hpR : p ∈ R := by
    have h1 : p ∈ A.boundaryIdeal R := by rw [hπR]; exact Submodule.subset_span rfl
    exact (hI.at_pt (isOpenSubspace_self hWv) hWq.1 hRW).1 h1
  have hp0 : p ≠ 0 := by
    obtain ⟨γ, a, b, -, hu⟩ := hCmon
    intro h; apply hu.2.1; rw [h, zero_div]
  have hpU : IsUnitIn η.R p := ⟨by rw [hηR]; trivial, hp0, by rw [hηR]; trivial⟩
  have hloc : ∀ f ∈ η.R, ∃ b ∈ R, IsUnitIn η.R b ∧ f * b ∈ R := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hOch.2.1 f
    exact ⟨b, hOR hb, ⟨by rw [hηR]; trivial, hb0, by rw [hηR]; trivial⟩,
      by rw [div_mul_cancel₀ a hb0]; exact hOR ha⟩
  have hInv : IsStable A.c A.F.X s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqv := (hChF.isEquivariant_and_isEquivariant_blowup A.c hXv A.F.inv hInv).2
  have hpMono : p ∈ monomials A.boundaryIdeal R := ⟨hpR, hp0, by rw [hπR]; exact span_singleton_subset_radical hpR⟩
  have hMem : ∀ q ∈ l, IsMember A.c R q := by
    obtain ⟨l', rfl, hl'⟩ := hw
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl rfl
    · obtain ⟨m, hm, hqm⟩ := exists_mem_of_forall₂_of_mem hl' hq
      exact Or.inr ⟨m, hm, hqm⟩
  have hP' : ∀ q ∈ trivialPresentation vk A.K hlev :: l, MapsCoeffsInto q.τ (R : Set A.K) ∧ ScalesByUnit (R : Set A.K) q.τ p ∧ C.PreservesCoordinates q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨mapsCoeffsInto_trivialPresentation hlev R.zero_mem, scalesByUnit_trivialPresentation hlev R p, preservesCoordinates_trivialPresentation hlev C⟩
    · have hk : MapsCoeffsInto q.τ (R : Set A.K) := hEqv R hRW q (hMem q hq)
      exact ⟨hk, (hChF.mono_eqv A.c hXm hXo A.F.inv R hRpt ⟨R₁, hR₁, hd1⟩ q (hMem q hq) hk).2 p hpMono,
        hkept q hq⟩
  obtain ⟨T, s', z, j, C', hTf, hTR, hjT, hj0, ⟨N, hpN⟩, hkeepT, rfl, hzs, rfl, -, -, -, -, -, -, hmonz, hC's⟩ :=
    hChartFromBlowup η η R (trivialPresentation vk A.K hlev :: l) (trivialPresentation vk A.K hlev) C p hRpt hcen hpU hloc (by simp) hP' hηR
      (fun f _ => (gaussNorm_trivialPresentation_expansion hlev η f).symm) hCden hpR hCmon hpx hCs
  have hdomz : Dominates C'.R R := dominates_of_hasCenter (le_of_mem_spec_normalizedBlowupChart hB hzs) hcen C'.cen
  obtain ⟨I, hIst, hzI⟩ := hMA A s R C'.R l T j p hs hRW hw hTf hTR hπR
    ⟨N, Submodule.subset_span hpN⟩ (fun q hq => hkeepT q (List.mem_cons_of_mem _ hq)) hjT hj0 hzs hdomz
  have hzloc : IsLocalSubalgebra C'.R := hPt.cen_loc C'.cen
  have hπz : A.boundaryIdeal C'.R = span C'.R {p} := by
    show pullback A.F.X A.F.π C'.R = span C'.R {p}
    rw [hI.pull_at hXv hR₁ hzloc (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.dominates_trans hdomz hd1), ← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.span_span_of_le hdomz.1,
      ← hI.pull_at hXv hR₁ hRloc hd1]
    have h2 : pullback A.F.X A.F.π R = span R {p} := hπR
    rw [h2, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.span_span_of_le hdomz.1]
  have hrad : radical C'.R (A.boundaryIdeal C'.R) = radical C'.R {algebraMap k A.K C'.ϖ * ∏ j, C'.x' j} := by
    rw [hπz, radical_span]; exact radical_eq_radical_simplexConstant_mul_prod_frameCoord hRS C' (le_of_mem_spec_normalizedBlowupChart hB hzs hpR) hp0 hmonz
  obtain ⟨L, -⟩ := hRS.toLog C' (A.boundaryIdeal C'.R) hC's hrad
  exact ⟨I, hIst, C'.R, ⟨hzI, C'.cen⟩, ⟨L⟩, hdomz⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
