import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CellIdealFactors
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_dominated_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {S : Subalgebra vk.integer K}
    (hS : S ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates S R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨R, hR, hd⟩

theorem le_of_mem_spec {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem exists_local_structure_of_isCenterOnModel (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    (hw : w ∈ A.F.tube A.variety) {s : IdealSheaf vk B.K} {R : Subalgebra vk.integer B.K} (hR : IsCenterOnModel B.F s w' R) :
    ∃ R₁ RX px, R₁ ∈ B.variety ∧ Dominates R R₁ ∧ w'.HasCenter R₁ ∧ RX ∈ A.variety ∧ w.HasCenter RX ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous A.F.G px ∧
      px ≠ 0 ∧ A.F.π RX = span RX {px} ∧ B.boundaryIdeal R = span R {i px} ∧ (∀ x ∈ RX, i x ∈ R₁) ∧
      (∀ a, v a ∈ R₁ ∧ v a ≠ 0 ∧ i px ^ N a / v a ∈ R₁) ∧ IsLocalSubalgebra R := by
  obtain ⟨R₁, hR₁, hd⟩ := exists_dominated_of_mem_normalizedBlowup hR.1
  have hc₁ : w'.HasCenter R₁ := hasCenter_of_dominates hR.2 hd
  obtain ⟨RX, px, hRX, hcX, hpx, hpx0, hπ⟩ := exists_homogeneous_generator_boundaryIdeal hL A hw
  have hloc : IsLocalSubalgebra R := hL.valuation_point.cen_loc hR.2
  obtain ⟨R₃, hR₃, hd₃, -, hc₃, -, hg⟩ := exists_center_under_cube_point hL hQ hc hr hR₁ hc₁
  have e := hL.valuation_point.cen_uniq A.F.var hR₃ hRX hc₃ hcX
  subst e
  refine ⟨R₁, R₃, px, hR₁, hd, hc₁, hR₃, hcX, hpx, hpx0, hπ,
    boundaryIdeal_eq_span_singleton_of_dominates_cube hL hQ hc hr hR₃ hcX hπ hR₁ hc₁ hloc hd, fun x hx => hd₃.1 ⟨x, hx, rfl⟩, fun a => ?_, hloc⟩
  obtain ⟨h1, h2, h3, -⟩ := hg px hπ a
  exact ⟨h1, h2, h3⟩

theorem forall₂_exists_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem forall₂_exists_of_mem_left {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem exists_wordAt_of_dominates (A : LocalizedFrame vk) {R R₁ : Subalgebra vk.integer A.K} (hR₁ : R₁ ∈ A.variety) (hd : Dominates R R₁) :
    ∃ l, A.c.IsPresentationWordAt R (A.c.tor :: l) ∧ ∀ q ∈ l, q.T ∈ R := by
  classical
  let f : PresentationFamily A.F.X → LocalPresentation vk A.K := fun m => m.p (Classical.choose (m.cover R₁ hR₁))
  have hf : ∀ m : PresentationFamily A.F.X, f m ∈ m.presentationsAt R ∧ (f m).T ∈ R := by
    intro m
    have h := Classical.choose_spec (m.cover R₁ hR₁)
    exact ⟨⟨_, rfl, R₁, h, hd⟩, hd.1 (le_of_mem_spec h ((m.chart _).2.2.1.1))⟩
  refine ⟨A.c.M.map f, ⟨_, rfl, ?_⟩, ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun m _ => (hf m).1
  · intro q hq
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hq
    exact (hf m).2

theorem T_mem_of_mem_at {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V) {R : Subalgebra vk.integer K} {q : LocalPresentation vk K}
    (hq : q ∈ m.presentationsAt R) : q.T ∈ R := by
  obtain ⟨i, rfl, R₀, h, hd⟩ := hq
  exact hd.1 (le_of_mem_spec h ((m.chart i).2.2.1.1))
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
