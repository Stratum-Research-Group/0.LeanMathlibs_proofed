import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeExtraVariables
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem gaussPointLocalData_cube (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hG : GaussPointsOfCubes vk)
    (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hGaussPointSeparation : GlobalPrincipalization.GaussPointSeparation vk) (Y : CubeSystem vk) (i : ℕ) (w : (Y.A ∅).Point)
    (Ξ : IdealSheaf vk (Y.A (ValuationSpaceFamilies.cubeVariables i)).K) (J₀ : IdealSheaf vk (Y.A ∅).K) (Q : Set (↥(ValuationSpaceFamilies.cubeVariables i) → ℝ))
    (hw : w ∈ (Y.A ∅).F.normalizedTube) (hΞ : (Y.A _).IsStableIdeal Ξ) (hJ : (Y.A _).IsStableIdeal J₀) (hQc : IsCompact Q) (hQn : Q.Nonempty)
    (hQr : ∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0)
    (hyp : ∀ z : (Y.A (ValuationSpaceFamilies.cubeVariables i)).Point, Y.LiesOverClass w z → (fun v : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.logCoordinate v.1 v.2 z) ∈ Q →
      HasNormalizedTubeNeighborhood (Y.A _).F ((Y.A _).BoundsIdealAt Ξ (Y.A _).unitIdeal) z)
    (η : (Y.A ∅).Point) (hη : (Y.A ∅).c.IsGaussPoint w η) :
    GaussPointLocalData (Y.A ∅) (Y.A (ValuationSpaceFamilies.cubeVariables i)) (Y.i (Finset.empty_subset _)) (fun b : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(ValuationSpaceFamilies.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
  have E := gaussPoint_properties hL hFC hExistsUniqueGaussPoint hGaussPointSeparation _ w hw η hη
  refine ⟨isCube_over_empty Y i, E.1, E.2.1, hΞ, hJ, ?_, hQn.image _, ?_, ?_⟩
  · exact hQc.image (continuous_pi fun b => Real.continuous_exp.comp (continuous_apply b))
  · rintro r ⟨q, hq, rfl⟩ b
    exact ⟨Real.exp_lt_exp.2 (hQr q hq b).1, Real.exp_lt_one_iff.2 (hQr q hq b).2⟩
  · rintro r ⟨q, hq, rfl⟩ ζ hζ
    have hnm : (Y.A ∅).idealNorm (Y.A ∅).F.π η = Real.exp (-1) := E.1.2
    have hζt := ((hG _ _ _ _ _ _ (isCube_over_empty Y i)).2 η ζ _ E.1.1 (fun b => ⟨by
      simp only [pow_one, hnm]; exact (Real.exp_lt_exp.2 (hQr q hq b).1).le,
      (Real.exp_lt_one_iff.2 (hQr q hq b).2).le⟩) hζ).1
    obtain ⟨w₂, -, hr₂, hnm₂, -⟩ := (hFL.cube_properties _ _ _ _ _ _ (isCube_over_empty Y i)).2.2.2.2.2.2.1 ζ hζt
    obtain rfl := isRestriction_unique hr₂ hζ.1
    have hζL : ζ ∈ (Y.A (ValuationSpaceFamilies.cubeVariables i)).F.normalizedTube := ⟨hζt, hnm₂.trans hnm⟩
    have hover : Y.LiesOverClass w ζ := ⟨hζL, w₂, E.2.2.1, hζ.1⟩
    have hlq : (fun v : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.logCoordinate v.1 v.2 ζ) = q := funext fun b => by
      show Real.log (ζ.v (Y.μ b.1 b.2)) = q b
      rw [hζ.2.2.1 b]
      exact Real.log_exp _
    obtain ⟨N, -, hN, hP⟩ := hyp ζ hover (hlq ▸ hq)
    have hsee := hP ζ ⟨hN, hζL⟩
    have hst := hC.see.st (Y.A (ValuationSpaceFamilies.cubeVariables i))
    exact ((hC.see.ops _ Ξ _ _ hΞ.1 hst.1.1 hst.1.1 ζ hζt).2.2.2.1).1 hsee

noncomputable def extraVariable {υ : Type} [Fintype υ] (N : υ → ℕ) (a : υ) : ValuationSpaceFamilies.VariableIndex :=
  Sum.inr (((Fintype.equivFin υ a : Fin _) : ℕ), N a - 1)
noncomputable def extraVariables {υ : Type} [Fintype υ] (N : υ → ℕ) : Finset ValuationSpaceFamilies.VariableIndex :=
  Finset.univ.image (extraVariable N)

theorem extraVariable_mem_extraVariables {υ : Type} [Fintype υ] (N : υ → ℕ) (a : υ) : extraVariable N a ∈ extraVariables N :=
  Finset.mem_image_of_mem _ (Finset.mem_univ a)
theorem extraVariable_injective {υ : Type} [Fintype υ] (N : υ → ℕ) : Function.Injective (extraVariable N) := by
  intro a b h
  simp only [extraVariable, Sum.inr.injEq, Prod.mk.injEq] at h
  exact (Fintype.equivFin υ).injective (Fin.ext h.1)
theorem exists_extraVariable_eq_of_mem {υ : Type} [Fintype υ] (N : υ → ℕ) (x : ValuationSpaceFamilies.VariableIndex) (hx : x ∈ extraVariables N) : ∃ a, extraVariable N a = x := by
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
  exact ⟨a, ha⟩
theorem extraVariable_not_mem_cube {υ : Type} [Fintype υ] (N : υ → ℕ) (i : ℕ) (a : υ) : extraVariable N a ∉ ValuationSpaceFamilies.cubeVariables i := by
  intro h
  obtain ⟨l, hl⟩ := exists_eq_inl_of_mem_cube i _ h
  simp [extraVariable] at hl
theorem not_mem_extraVariables_of_mem_cube {υ : Type} [Fintype υ] (N : υ → ℕ) (i : ℕ) (x : ValuationSpaceFamilies.VariableIndex) (hx : x ∈ ValuationSpaceFamilies.cubeVariables i) :
    x ∉ extraVariables N := by
  intro h
  obtain ⟨a, rfl⟩ := exists_extraVariable_eq_of_mem N x h
  exact extraVariable_not_mem_cube N i a hx
theorem bound_extraVariable {υ : Type} [Fintype υ] (N : υ → ℕ) (hN : ∀ a, 0 < N a) (a : υ) : variableBoundExponent (extraVariable N a) = N a := by
  simp only [extraVariable, variableBoundExponent]
  exact Nat.sub_add_cancel (hN a)
theorem cubeVariable_bound_eq_one (i : ℕ) (x : ValuationSpaceFamilies.VariableIndex) (hx : x ∈ ValuationSpaceFamilies.cubeVariables i) : variableBoundExponent x = 1 := by
  obtain ⟨l, rfl⟩ := exists_eq_inl_of_mem_cube i x hx
  rfl

theorem comp_eq_of_subset (Y : CubeSystem vk) {R S T : Finset ValuationSpaceFamilies.VariableIndex} (h : R ⊆ S) (h' : S ⊆ T) (h'' : R ⊆ T) :
    (Y.i h').comp (Y.i h) = Y.i h'' :=
  AlgHom.ext fun f => Y.i_i h h' f

theorem cubeSquare_cubeVariables_extraVariables (Y : CubeSystem vk) (i : ℕ) {υ : Type} [Fintype υ] (N : υ → ℕ) (hN : ∀ a, 0 < N a) :
    CubeSquare (Y.A ∅) (Y.A (ValuationSpaceFamilies.cubeVariables i)) (Y.A (extraVariables N)) (Y.A (ValuationSpaceFamilies.cubeVariables i ∪ extraVariables N)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.μ b.1 b.2) (Y.i (Finset.empty_subset _)) (fun a => Y.μ (extraVariable N a) (extraVariable_mem_extraVariables N a)) N
      (Y.i Finset.subset_union_left) (Y.i Finset.subset_union_right) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isCube_of_injective_relabelling Y (Finset.empty_subset _) (extraVariable N) (extraVariable_mem_extraVariables N) (fun a => Finset.notMem_empty _) (extraVariable_injective N)
      (fun y hy _ => exists_extraVariable_eq_of_mem N y hy) _ _ (fun _ => rfl) (fun a => (bound_extraVariable N hN a).symm)
  · exact isCube_of_injective_relabelling Y Finset.subset_union_left (extraVariable N) (fun a => Finset.mem_union_right _ (extraVariable_mem_extraVariables N a))
      (extraVariable_not_mem_cube N i) (extraVariable_injective N)
      (fun y hy hy' => exists_extraVariable_eq_of_mem N y ((Finset.mem_union.1 hy).resolve_left hy')) _ _
      (fun a => Y.i_μ _ _ _) (fun a => (bound_extraVariable N hN a).symm)
  · exact isCube_of_injective_relabelling Y Finset.subset_union_right (Subtype.val : ↥(ValuationSpaceFamilies.cubeVariables i) → ValuationSpaceFamilies.VariableIndex)
      (fun b => Finset.mem_union_left _ b.2) (fun b => not_mem_extraVariables_of_mem_cube N i b.1 b.2) Subtype.val_injective
      (fun y hy hy' => ⟨⟨y, (Finset.mem_union.1 hy).resolve_right hy'⟩, rfl⟩) _ _
      (fun b => Y.i_μ _ _ _) (fun b => (cubeVariable_bound_eq_one i b.1 b.2).symm)
  · rw [comp_eq_of_subset Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
    refine isCube_of_injective_relabelling Y (Finset.empty_subset _) (Sum.elim (Subtype.val : ↥(ValuationSpaceFamilies.cubeVariables i) → ValuationSpaceFamilies.VariableIndex) (extraVariable N))
      (fun x => ?_) (fun x => Finset.notMem_empty _) ?_ ?_ _ _ (fun x => ?_) (fun x => ?_)
    · rcases x with b | a
      · exact Finset.mem_union_left _ b.2
      · exact Finset.mem_union_right _ (extraVariable_mem_extraVariables N a)
    · rintro (b | a) (b' | a') h
      · exact congrArg Sum.inl (Subtype.val_injective h)
      · have h' : b.1 = extraVariable N a' := h
        exact absurd (h' ▸ b.2) (extraVariable_not_mem_cube N i a')
      · have h' : extraVariable N a = b'.1 := h
        exact absurd (h' ▸ b'.2) (extraVariable_not_mem_cube N i a)
      · exact congrArg Sum.inr (extraVariable_injective N h)
    · intro y hy _
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
      · obtain ⟨a, rfl⟩ := exists_extraVariable_eq_of_mem N y hy
        exact ⟨Sum.inr a, rfl⟩
    · rcases x with b | a
      · exact Y.i_μ _ _ _
      · exact Y.i_μ _ _ _
    · rcases x with b | a
      · exact (cubeVariable_bound_eq_one i b.1 b.2).symm
      · exact (bound_extraVariable N hN a).symm
  · intro f
    rw [Y.i_i, Y.i_i]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeExtraVariables
