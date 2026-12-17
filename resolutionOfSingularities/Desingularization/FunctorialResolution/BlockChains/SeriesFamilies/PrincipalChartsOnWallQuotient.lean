import Desingularization.SemistableReduction.SeriesFamilies.PrincipalChartsOnWallQuotient
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PrincipalPullOnWallQuotient
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedCharts.exists_chart_principal_of_mem_wallQuotientOpen (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {N M : ℕ}
    {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (hsI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (hUo : Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)))
    (ha : Desingularization.LogRegularModels.IsCoherentIdeal A.space a) (hb : Desingularization.LogRegularModels.IsCoherentIdeal A.space b) {R : Subalgebra k A.K} (hR : R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) :
    ∃ (D : Subalgebra k A.K) (f g : A.K), Desingularization.LogRegularModels.IsAffineChart D ∧ R ∈ Desingularization.LogRegularModels.spec D ∧ Desingularization.LogRegularModels.spec D ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b ∧ f ≠ 0 ∧
      g ≠ 0 ∧ (g / f)⁻¹ ∈ D ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec D, Desingularization.LogRegularModels.pullback A.space a R' = Desingularization.LogRegularModels.spanIn R' {f} ∧ Desingularization.LogRegularModels.pullback A.space b R' = Desingularization.LogRegularModels.spanIn R' {g} := by
  set W := Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)
  have hWv : Desingularization.LogRegularModels.IsNormalVariety W := (hN.var A.F.var hsI).1
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  have hOver : LiesOver W A.space := fun R' hR' => by
    obtain ⟨Rx, hRx, _, _, _, _, _, _, hdom⟩ := hR'
    exact ⟨Rx, hRx, hdom⟩
  have hIa : Desingularization.LogRegularModels.IsCoherentIdeal W (Desingularization.LogRegularModels.pullback A.space a) := (hI.pull_idl A.F.var hWo hOver ha).1
  have hIb : Desingularization.LogRegularModels.IsCoherentIdeal W (Desingularization.LogRegularModels.pullback A.space b) := (hI.pull_idl A.F.var hWo hOver hb).1
  obtain ⟨D0, hD0, hRD0, hD0U⟩ := hUo.2 R hR
  obtain ⟨⟨f0, hf0, hfa⟩, ⟨g0, hg0, hgb⟩⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedCharts.pull_isPrincipal_of_mem_wallQuotientOpen hI hB hN hsI hR
  obtain ⟨φ, hφ, hφu, f, hf, hfD1⟩ := exists_away_eq_spanIn_singleton_of_stalk hB hIa hD0 (hD0U.trans hUo.1) hRD0 hfa hf0
  have hD1 := hB.away_chart hD0 hφ hφu.2.1
  have hD1s : Desingularization.LogRegularModels.spec (away D0 φ) ⊆ Desingularization.LogRegularModels.spec D0 := by
    rw [hD1.2]
    exact fun R' h => h.1
  have hRD1 : R ∈ Desingularization.LogRegularModels.spec (away D0 φ) := by
    rw [hD1.2]
    exact ⟨hRD0, hφu⟩
  obtain ⟨ψ, hψ, hψu, g, hg, hgD2⟩ :=
    exists_away_eq_spanIn_singleton_of_stalk hB hIb hD1.1 ((hD1s.trans hD0U).trans hUo.1) hRD1 hgb hg0
  have hD2 := hB.away_chart hD1.1 hψ hψu.2.1
  have hD2s : Desingularization.LogRegularModels.spec (away (away D0 φ) ψ) ⊆ Desingularization.LogRegularModels.spec (away D0 φ) := by
    rw [hD2.2]
    exact fun R' h => h.1
  have hRD2 : R ∈ Desingularization.LogRegularModels.spec (away (away D0 φ) ψ) := by
    rw [hD2.2]
    exact ⟨hRD1, hψu⟩
  have hU2 : Desingularization.LogRegularModels.spec (away (away D0 φ) ψ) ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b := (hD2s.trans hD1s).trans hD0U
  refine ⟨away (away D0 φ) ψ, f, g, hD2.1, hRD2, hU2, hf, hg, ?_,
    fun R' hR' => ⟨hfD1 R' (hD2s hR'), hgD2 R' hR'⟩⟩
  rw [hB.mem_local]
  intro R' hR'
  have hab := (hU2 hR').2.1
  rw [hfD1 R' (hD2s hR'), hgD2 R' hR'] at hab
  obtain ⟨r, hr, hrf⟩ := mem_spanIn_singleton.1 (hab (subset_spanIn _ _ rfl))
  have key : (g / f)⁻¹ = r := by
    rw [inv_div, hrf]
    field_simp
  rw [key]
  exact hr

end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
