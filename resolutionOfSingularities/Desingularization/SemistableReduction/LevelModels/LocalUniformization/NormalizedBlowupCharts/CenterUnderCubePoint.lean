import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointOnCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_span_singleton {R : Subalgebra vk.integer K} {x g : K} : x ∈ span R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : span S (span R T) = span S T := by
  apply le_antisymm
  · unfold span
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : (a • y : K) = (⟨(a : K), h a.2⟩ : S) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · unfold span
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem span_image_span (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (h : ∀ x ∈ R, i x ∈ S)
    (T : Set K) : span S (i '' span R T) = span S (i '' T) := by
  apply le_antisymm
  · unfold span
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
  · unfold span
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))

theorem pullback_congr {W : ModelSpace vk K} {J J' : IdealSheaf vk K} (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext S
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem exists_center_under_cube_point (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ B.variety) (hc' : w'.HasCenter R') :
    ∃ R ∈ A.variety, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ Dominates (R'.comap (i.restrictScalars vk.integer)) R ∧ w.HasCenter R ∧
      (∀ J : IdealSheaf vk A.K, pullbackIdeal i A.variety J R' = span R' (i '' J R)) ∧
      (∀ g, A.F.π R = span R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ radical R' {v a}) := by
  have hR'm : R' ∈ cubeModelSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  obtain ⟨R, hR, hd, -, -, -, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' hR'm
  exact ⟨R, hR, hd, hdom, hasCenter_of_dominates (hasCenter_comap_of_isRestriction i hr hc') hdom, hpull, fun g hπ => (hg g hπ).2⟩

theorem pullback_pullbackIdeal_of_dominates_cube (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra vk.integer A.K} (hR₃ : R₃ ∈ A.variety) (hc₃ : w.HasCenter R₃)
    {R' S : Subalgebra vk.integer B.K} (hR' : R' ∈ B.variety) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Dominates S R')
    (J : IdealSheaf vk A.K) : pullback B.variety (pullbackIdeal i A.variety J) S = span S (i '' J R₃) ∧ ∀ x ∈ R₃, i x ∈ S := by
  obtain ⟨R, hR, hd, -, hcR, hpull, -⟩ := exists_center_under_cube_point hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  refine ⟨?_, fun x hx => hSR'.1 (hd.1 ⟨x, hx, rfl⟩)⟩
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, span_span_of_le hSR'.1]

theorem exists_homogeneous_generator_boundaryIdeal (hL : AlgebraicLemmas vk) (A : LocalizedFrame vk) {w : A.Point} (hw : w ∈ A.F.tube A.variety) :
    ∃ RX px, RX ∈ A.variety ∧ w.HasCenter RX ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous A.F.G px ∧ px ≠ 0 ∧ A.F.π RX = span RX {px} := by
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
    obtain ⟨r, -, hr⟩ := mem_span_singleton.1 this
    exact hf0 (by simpa using hr)
  obtain ⟨t, htS, ht0, ht⟩ := hL.base.gen_of_princ hloc hg0 (by rw [← hS RX hspec, hg])
  exact ⟨RX, t, hRX, hc, hhom t htS, ht0, by rw [hS RX hspec, ht]⟩

theorem boundaryIdeal_eq_span_singleton_of_dominates_cube (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {RX : Subalgebra vk.integer A.K} (hRX : RX ∈ A.variety) (hcX : w.HasCenter RX) {px : A.K} (hpx : A.F.π RX = span RX {px})
    {R' S : Subalgebra vk.integer B.K} (hR' : R' ∈ B.variety) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Dominates S R') :
    B.boundaryIdeal S = span S {i px} := by
  have e : pullback B.variety B.F.π = pullback B.variety (pullbackIdeal i A.variety A.F.π) := pullback_congr hc.π_eq
  obtain ⟨h1, h2⟩ := pullback_pullbackIdeal_of_dominates_cube hL hQ hc hr hRX hcX hR' hc' hS hSR' A.F.π
  show pullback B.variety B.F.π S = _
  rw [e, h1, hpx, span_image_span i h2, Set.image_singleton]
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
