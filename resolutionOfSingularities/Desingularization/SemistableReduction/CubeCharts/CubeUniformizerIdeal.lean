import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.CubeChartProperties
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
import Desingularization.SemistableReduction.CubeCharts.GaussPointsOfCube
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  apply le_antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : (a • y : K) = (⟨(a : K), h a.2⟩ : S) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {S : Subalgebra k K'} (h : ∀ x ∈ R, i x ∈ S)
    (T : Set K) : Desingularization.LogRegularModels.spanIn S (i '' Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S (i '' T) := by
  apply le_antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction (p := fun x _ => i x ∈ Submodule.span S (i '' T))
      (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : i (a • y) = (⟨i a, h a a.2⟩ : S) • i y := by
      show i ((a : K) * y) = i a * i y
      rw [map_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))

theorem pullback_congr {W : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : Desingularization.LogRegularModels.pullback W J = Desingularization.LogRegularModels.pullback W J' := by
  funext S
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩
end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem exists_lies_over_of_isCube (hL : LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') :
    ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ Desingularization.LogRegularModels.Dominates (R'.comap i) R ∧ w.HasCenter R ∧
      (∀ J : Desingularization.LogRegularModels.IdealSheaf k A.K, pullAlong i A.space J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R)) ∧
      (∀ g, A.F.π R = Desingularization.LogRegularModels.spanIn R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ Desingularization.LogRegularModels.radical R' {v a}) := by
  have hR'm : R' ∈ cubeExtensionSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  obtain ⟨R, hR, hd, -, -, -, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' hR'm
  exact ⟨R, hR, hd, hdom, hasCenter_of_dominates (hasCenter_comap_of_isRestriction i hr hc') hdom, hpull, fun g hπ => (hg g hπ).2⟩

theorem pullback_pullAlong_eq_spanIn_image_of_isCube (hL : LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra k A.K} (hR₃ : R₃ ∈ A.space) (hc₃ : w.HasCenter R₃)
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R')
    (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) S = Desingularization.LogRegularModels.spanIn S (i '' J R₃) ∧ ∀ x ∈ R₃, i x ∈ S := by
  obtain ⟨R, hR, hd, -, hcR, hpull, -⟩ := exists_lies_over_of_isCube hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  refine ⟨?_, fun x hx => hSR'.1 (hd.1 ⟨x, hx, rfl⟩)⟩
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, spanIn_spanIn_of_le hSR'.1]

theorem exists_homogeneous_generator_boundaryIdeal (hL : LocalAlgebraInputs k) (A : LocalizedFrame k) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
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

theorem uniformizerIdeal_eq_spanIn_image_of_isCube (hL : LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {RX : Subalgebra k A.K} (hRX : RX ∈ A.space) (hcX : w.HasCenter RX) {px : A.K} (hpx : A.F.π RX = Desingularization.LogRegularModels.spanIn RX {px})
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R') :
    B.uniformizerIdeal S = Desingularization.LogRegularModels.spanIn S {i px} := by
  have e : Desingularization.LogRegularModels.pullback B.space B.F.π = Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space A.F.π) := pullback_congr hc.π_eq
  obtain ⟨h1, h2⟩ := pullback_pullAlong_eq_spanIn_image_of_isCube hL hQ hc hr hRX hcX hR' hc' hS hSR' A.F.π
  show Desingularization.LogRegularModels.pullback B.space B.F.π S = _
  rw [e, h1, hpx, spanIn_image_spanIn i h2, Set.image_singleton]
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
