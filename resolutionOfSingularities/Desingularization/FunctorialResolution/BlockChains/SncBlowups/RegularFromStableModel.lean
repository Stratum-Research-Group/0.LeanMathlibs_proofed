import Desingularization.SemistableReduction.SncBlowups.RegularFromStableModel
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussExtensionRegularity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.GaussPointPrincipalization
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.keptRegularComesFromStableModel {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
    (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hPt : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    (hChartFromBlowup : ChartComesFromInvariantBlowup k) (hMA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealOfPreservedIdeal k) (hRS : RegularChartLogCoordCorrespondence k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.KeptRegularComesFromStableModel k := by
  intro A s η R l p C hs hηR hcn hw hπR hCden hCmon hpx hkept
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  have hXm : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := isOpenSubspace_self hXv
  obtain ⟨hRW, hcen⟩ := hcn
  have hWm : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := hM.isModel_blowup hXm hs.1
  obtain ⟨hWv, hWinv, -, hWq, -, -⟩ := hM.var hWm
  have hRW' := hRW
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hRW'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  obtain ⟨O, hOch, -, hRO, -⟩ := hWinv R hRW
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hRpt : IsPoint R := ⟨O, hOch, hRO⟩
  have hpR : p ∈ R := by
    have h1 : p ∈ A.uniformizerIdeal R := by rw [hπR]; exact Submodule.subset_span rfl
    exact (hI.at_pt (isOpenSubspace_self hWv) hWq.1 hRW).1 h1
  have hp0 : p ≠ 0 := by
    obtain ⟨a, hu⟩ := hCmon
    intro h; apply hu.2.1; rw [h, zero_div]
  have hpU : Desingularization.LogRegularModels.IsUnitIn η.R p := ⟨by rw [hηR]; trivial, hp0, by rw [hηR]; trivial⟩
  have hloc : ∀ f ∈ η.R, ∃ b ∈ R, Desingularization.LogRegularModels.IsUnitIn η.R b ∧ f * b ∈ R := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hOch.2.1 f
    exact ⟨b, hOR hb, ⟨by rw [hηR]; trivial, hb0, by rw [hηR]; trivial⟩,
      by rw [div_mul_cancel₀ a hb0]; exact hOR ha⟩
  have hInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.F.X s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqv := (hChF.eqv_of_inv_blowup A.c hXv A.F.inv hInv).2
  have hpMono : p ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R := ⟨hpR, hp0, by rw [hπR]; exact spanIn_singleton_subset_radical hpR⟩
  have hMem : ∀ q ∈ l, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R q := by
    obtain ⟨l', rfl, hl'⟩ := hw
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl rfl
    · obtain ⟨m, hm, hqm⟩ := exists_mem_left_of_forall₂ hl' hq
      exact Or.inr ⟨m, hm, hqm⟩
  have hP' : ∀ q ∈ trivialPresentation k A.K :: l, PreservesCoeffs q.τ (R : Set A.K) ∧ MapsToUnitMultiple (R : Set A.K) q.τ p ∧ C.PreservesChart q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨preservesCoeffs_trivialPresentation R.zero_mem, mapsToUnitMultiple_trivialPresentation R p, preservesChart_trivialPresentation C⟩
    · have hk : PreservesCoeffs q.τ (R : Set A.K) := hEqv R hRW q (hMem q hq)
      exact ⟨hk, (hChF.mono_eqv A.c hXm hXo A.F.inv R hRpt ⟨R₁, hR₁, hd1⟩ q (hMem q hq) hk).2 p hpMono,
        hkept q hq⟩
  obtain ⟨T, s', z, j, C', hTf, hTR, hjT, hj0, ⟨N, hpN⟩, hkeepT, rfl, hzs, rfl, -, -, -, -, -, -, hmonz⟩ :=
    hChartFromBlowup η η R (trivialPresentation k A.K :: l) (trivialPresentation k A.K) C p hRpt hcen hpU hloc (by simp) hP' hηR
      (fun f _ => (gaussNorm_trivialPresentation_expand η f).symm) hCden hpR hCmon hpx
  have hdomz : Desingularization.LogRegularModels.Dominates C'.R R := dominates_of_le_of_hasCenter (le_of_mem_spec_normalizedBlowupChart hB hzs) hcen C'.cen
  obtain ⟨I, hIst, hzI⟩ := hMA A s R C'.R l T j p hs hRW hw hTf hTR hπR
    ⟨N, Submodule.subset_span hpN⟩ (fun q hq => hkeepT q (List.mem_cons_of_mem _ hq)) hjT hj0 hzs hdomz
  have hzloc : IsLocalSubalgebra C'.R := hPt.cen_loc C'.cen
  have hπz : A.uniformizerIdeal C'.R = Desingularization.LogRegularModels.spanIn C'.R {p} := by
    show Desingularization.LogRegularModels.pullback A.F.X A.F.π C'.R = Desingularization.LogRegularModels.spanIn C'.R {p}
    rw [hI.pull_at hXv hR₁ hzloc (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.dominates_trans hdomz hd1), ← Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le hdomz.1,
      ← hI.pull_at hXv hR₁ hRloc hd1]
    have h2 : Desingularization.LogRegularModels.pullback A.F.X A.F.π R = Desingularization.LogRegularModels.spanIn R {p} := hπR
    rw [h2, Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le hdomz.1]
  have hrad : Desingularization.LogRegularModels.radical C'.R (A.uniformizerIdeal C'.R) = Desingularization.LogRegularModels.radical C'.R {∏ i, C'.x i} := by
    rw [hπz, radical_spanIn]; exact radical_singleton_eq_radical_prod_monomialCoord hRS C' (le_of_mem_spec_normalizedBlowupChart hB hzs hpR) hp0 hmonz
  obtain ⟨L, -⟩ := hRS.toLog C' (A.uniformizerIdeal C'.R) hrad
  exact ⟨I, hIst, C'.R, ⟨hzI, C'.cen⟩, ⟨L⟩, hdomz⟩

end Desingularization.SemistableReduction.SingularLocusIdeals
