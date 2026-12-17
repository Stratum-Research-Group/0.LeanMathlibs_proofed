import Desingularization.SemistableReduction.CubeCharts.CubeUniformizerIdeal
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.GaussPointsOfCube
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isCubeVariables_of_isCube {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_lies_over_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') :
    ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ Desingularization.LogRegularModels.Dominates (R'.comap i) R ∧ w.HasCenter R ∧
      (∀ J : Desingularization.LogRegularModels.IdealSheaf k A.K, pullAlong i A.space J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R)) ∧
      (∀ g, A.F.π R = Desingularization.LogRegularModels.spanIn R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ Desingularization.LogRegularModels.radical R' {v a}) := by
  have hR'm : R' ∈ cubeExtensionSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  obtain ⟨R, hR, hd, -, -, -, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' hR'm
  exact ⟨R, hR, hd, hdom, hasCenter_of_dominates (hasCenter_comap_of_isRestriction i hr hc') hdom, hpull, fun g hπ => (hg g hπ).2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.pullback_pullAlong_eq_spanIn_image_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra k A.K} (hR₃ : R₃ ∈ A.space) (hc₃ : w.HasCenter R₃)
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R')
    (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) S = Desingularization.LogRegularModels.spanIn S (i '' J R₃) ∧ ∀ x ∈ R₃, i x ∈ S := by
  obtain ⟨R, hR, hd, -, hcR, hpull, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_lies_over_of_isCube hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  refine ⟨?_, fun x hx => hSR'.1 (hd.1 ⟨x, hx, rfl⟩)⟩
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, spanIn_spanIn_of_le hSR'.1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_homogeneous_generator_boundaryIdeal (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    ∃ RX px, RX ∈ A.space ∧ w.HasCenter RX ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A.F.G px ∧ px ≠ 0 ∧ A.F.π RX = Desingularization.LogRegularModels.spanIn RX {px} := by
  obtain ⟨RX, hRX, hc⟩ := hw.2.2
  obtain ⟨Ach, hch, hinv, hspec, hsub⟩ := A.F.inv RX hRX
  obtain ⟨S, -, hhom, hS⟩ := A.F.πinv Ach hch hinv hsub
  obtain ⟨S', -, -, ⟨f, hfS, hf0⟩, hS'⟩ := A.F.idl Ach hch hsub
  obtain ⟨g, hg⟩ := A.pp RX hRX
  have hloc : IsLocalSubalgebra RX := hL.valuation_point.cen_loc hc
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f ∈ A.F.π RX := by rw [hS' RX hspec]; exact Submodule.subset_span hfS
    rw [hg] at this
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton_iff.1 this
    exact hf0 (by simpa using hr)
  obtain ⟨t, htS, ht0, ht⟩ := hL.base.gen_of_princ hloc hg0 (by rw [← hS RX hspec, hg])
  exact ⟨RX, t, hRX, hc, hhom t htS, ht0, by rw [hS RX hspec, ht]⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.uniformizerIdeal_eq_spanIn_image_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {RX : Subalgebra k A.K} (hRX : RX ∈ A.space) (hcX : w.HasCenter RX) {px : A.K} (hpx : A.F.π RX = Desingularization.LogRegularModels.spanIn RX {px})
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R') :
    B.uniformizerIdeal S = Desingularization.LogRegularModels.spanIn S {i px} := by
  have e : Desingularization.LogRegularModels.pullback B.space B.F.π = Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space A.F.π) := pullback_congr hc.π_eq
  obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.pullback_pullAlong_eq_spanIn_image_of_isCube hL hQ hc hr hRX hcX hR' hc' hS hSR' A.F.π
  show Desingularization.LogRegularModels.pullback B.space B.F.π S = _
  rw [e, h1, hpx, spanIn_image_spanIn i h2, Set.image_singleton]
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
