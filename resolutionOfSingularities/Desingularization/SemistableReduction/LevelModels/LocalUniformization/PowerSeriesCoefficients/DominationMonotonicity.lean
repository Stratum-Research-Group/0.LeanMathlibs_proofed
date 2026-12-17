import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPointConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TranscendenceDegreeAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RenameCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialsPullback
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {R' : Subalgebra vk.integer K} (h : R' ∈ normalizedBlowup W J) :
    CommutativeAlgebra.IsLocalSubalgebra R' ∧ ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, j, -, -, A, -, hsp, hd⟩ := h
  exact ⟨(hB.spec_iff.1 hsp).1, R, hR, hd⟩

theorem pullback_mono_of_dominates (W : ModelSpace vk K) (J : IdealSheaf vk K) {R z : Subalgebra vk.integer K} (h : Dominates z R) :
    pullback W J R ⊆ pullback W J z := by
  intro x hx
  have h1 : x ∈ span z {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} := by
    show x ∈ Submodule.span z _
    have hx' : x ∈ Submodule.span R {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span h
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx1 hy1 => exact Submodule.add_mem _ hx1 hy1
    | smul a x _ hx1 =>
      have : a • x = (⟨(a : K), h.1 a.2⟩ : z) • x := rfl
      rw [this]; exact Submodule.smul_mem _ _ hx1
  have h2 : {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} ⊆ {f | ∃ R₀ ∈ W, Dominates z R₀ ∧ f ∈ J R₀} := by
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact ⟨R₀, hR₀, CubeMonomials.dominates_trans h hd, hf⟩
  exact Submodule.span_mono h2 h1

theorem monomials_anti {π π' : IdealSheaf vk K} {z : Subalgebra vk.integer K} (h : π z ⊆ π' z) {m : K} (hm : m ∈ monomials π' z) :
    m ∈ monomials π z :=
  ⟨hm.1, hm.2.1, h.trans hm.2.2⟩

theorem pullback_subset (hV : CommutativeAlgebra.VarietyProperties vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (z : Subalgebra vk.integer K) : pullback F.X F.π z ⊆ z := by
  apply CubeMonomials.span_subset_of_subset z z le_rfl
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 (CubeMonomials.boundaryIdeal_subset hV F hR hf)

theorem one_mem_monomials_pullback (hV : CommutativeAlgebra.VarietyProperties vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (z : Subalgebra vk.integer K) : (1 : K) ∈ monomials (pullback F.X F.π) z := by
  refine ⟨z.one_mem, one_ne_zero, fun f hf => ⟨pullback_subset hV F z hf, 1, ?_⟩⟩
  rw [pow_one]
  exact Submodule.mem_span_singleton.2 ⟨⟨f, pullback_subset hV F z hf⟩, mul_one f⟩

theorem presentationsAt_mono {V : ModelSpace vk K} (M : PresentationFamily V) {R R' : Subalgebra vk.integer K} (h : Dominates R' R)
    {p : LocalPresentation vk K} (hp : p ∈ M.presentationsAt R) : p ∈ M.presentationsAt R' := by
  obtain ⟨j, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨j, rfl, R₀, hR₀, CubeMonomials.dominates_trans h hd⟩
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_map_of_dominates (i : K →ₐ[k] K') {R y : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (hz : Dominates z (y.map (i.restrictScalars vk.integer)))
    (hy : Dominates y R) : Dominates z (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨(Subalgebra.map_mono hy.1).trans hz.1, ?_⟩
  rintro x ⟨⟨r, hr, rfl⟩, hnu⟩
  apply hz.2
  have hrR : ¬ IsUnitIn R r := fun hu => hnu (CubeMonomials.isUnitIn_map i R (R.map (i.restrictScalars vk.integer)) le_rfl r hu)
  have hry : r ∈ nonunitsIn y := hy.2 ⟨hr, hrR⟩
  refine ⟨⟨r, hry.1, rfl⟩, ?_⟩
  rintro ⟨-, h2, h3⟩
  apply hry.2
  refine ⟨hry.1, fun h0 => h2 (by simp [h0]), ?_⟩
  obtain ⟨s, hs, hsr⟩ := h3
  have : s = r⁻¹ := by
    apply i.toRingHom.injective
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
    exact hsr
  rw [← this]; exact hs
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialsPullback
