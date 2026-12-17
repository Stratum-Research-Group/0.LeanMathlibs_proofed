import Desingularization.SemistableReduction.SeriesFamilies.BallRankConditionDefs
import Desingularization.SemistableReduction.SeriesFamilies.AdjoinTranscendenceDegree
import Desingularization.SemistableReduction.SeriesFamilies.CubeRename
import Desingularization.SemistableReduction.SeriesFamilies.CubeDominatedPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.FrameLocalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_and_dominates_of_mem_blowup (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J) :
    BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ R ∈ W, Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, j, -, -, A, -, hsp, hd⟩ := h
  exact ⟨(hB.spec_iff.1 hsp).1, R, hR, hd⟩

theorem pull_subset_of_dominates (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) {R z : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates z R) :
    Desingularization.LogRegularModels.pullback W J R ⊆ Desingularization.LogRegularModels.pullback W J z := by
  intro x hx
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn z {f | ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates R R₀ ∧ f ∈ J R₀} := by
    show x ∈ Submodule.span z _
    have hx' : x ∈ Submodule.span R {f | ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates R R₀ ∧ f ∈ J R₀} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span h
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx1 hy1 => exact Submodule.add_mem _ hx1 hy1
    | smul a x _ hx1 =>
      have : a • x = (⟨(a : K), h.1 a.2⟩ : z) • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx1
  have h2 : {f | ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates R R₀ ∧ f ∈ J R₀} ⊆
      {f | ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates z R₀ ∧ f ∈ J R₀} := by
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact ⟨R₀, hR₀, CubeCodimension.dominates_trans h hd, hf⟩
  exact Submodule.span_mono h2 h1

theorem mem_monomials_of_subset {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ π' z) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π' z) :
    m ∈ Desingularization.LogRegularModels.monomials π z :=
  ⟨hm.1, hm.2.1, h.trans hm.2.2⟩

theorem pull_subset_self (hV : BirationalAlgebra.NormalVarietyProperties k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (z : Subalgebra k K) : Desingularization.LogRegularModels.pullback F.X F.π z ⊆ z := by
  apply CubeCodimension.spanIn_subset_of_le z z le_rfl
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 (CubeCodimension.frame_ideal_subset hV F hR hf)

theorem one_mem_monomials_pull (hV : BirationalAlgebra.NormalVarietyProperties k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (z : Subalgebra k K) :
    (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z := by
  refine ⟨z.one_mem, one_ne_zero, fun f hf => ⟨pull_subset_self hV F z hf, 1, ?_⟩⟩
  rw [pow_one]
  exact Submodule.mem_span_singleton.2 ⟨⟨f, pull_subset_self hV F z hf⟩, mul_one f⟩

theorem mem_presentationsAt_of_dominates {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) {R R' : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' R)
    {p : LocalPresentation k K} (hp : p ∈ M.presentationsAt R) : p ∈ M.presentationsAt R' := by
  obtain ⟨j, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨j, rfl, R₀, hR₀, CubeCodimension.dominates_trans h hd⟩
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_map_of_dominates (i : K →ₐ[k] K') {R y : Subalgebra k K} {z : Subalgebra k K'} (hz : Desingularization.LogRegularModels.Dominates z (y.map i))
    (hy : Desingularization.LogRegularModels.Dominates y R) : Desingularization.LogRegularModels.Dominates z (R.map i) := by
  refine ⟨(Subalgebra.map_mono hy.1).trans hz.1, ?_⟩
  rintro x ⟨⟨r, hr, rfl⟩, hnu⟩
  apply hz.2
  have hrR : ¬ Desingularization.LogRegularModels.IsUnitIn R r := fun hu => hnu (CubeCodimension.isUnitIn_map i R (R.map i) le_rfl r hu)
  have hry : r ∈ Desingularization.LogRegularModels.nonUnits y := hy.2 ⟨hr, hrR⟩
  refine ⟨⟨r, hry.1, rfl⟩, ?_⟩
  rintro ⟨-, h2, h3⟩
  apply hry.2
  refine ⟨hry.1, fun h0 => h2 (by simp [h0]), ?_⟩
  obtain ⟨s, hs, hsr⟩ := h3
  have : s = r⁻¹ := by
    apply i.toRingHom.injective
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
    exact hsr
  rw [← this]
  exact hs
end
end Desingularization.SemistableReduction.BallFamilies.FrameLocalization
